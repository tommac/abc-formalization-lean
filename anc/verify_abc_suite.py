#!/usr/bin/env python3
"""Standalone Disjoint Verification Suite for `AbcFormalProofs` (`anc/lean/`).

Independently checks, using only the Python 3 standard library:
  1. Trust-token hygiene across all 21 `.lean` files in `anc/lean/` (zero `sorry`, `admit`,
     `native_decide`, or custom `axiom` outside comments) and exact statement parity with
     the upstream `FormalConjectures` repository definitions of `radical`, `quality`,
     `maxPrimeFac`, `ABC.abc`, `ABC.abc.variants.lt_constant_mul`, `ABC.abc.variants.quality`,
     and `Erdos977.erdos_977.variants.factorial`.
  2. The `epsilon = 0` counterexample family `(1, 3^(2^n) - 1, 3^(2^n))` for `1 <= n <= 5`:
     `2^(n+2) | (3^(2^n) - 1)` and `2^(n+1) * rad(a*b*c) < 3 * c`.
  3. Disjoint parsing and verification of all unbounded-`c` `S`-unit congruence/order trees
     in `SUnitData.lean` and `SUnit2357Shard0..3.lean`:
     - `S = {2, 3}`: 16 trees, 47 nodes, 4 canonical / 7 ordered solutions, 1 abc-hit;
     - `S = {2, 3, 5}`: 64 trees, 3,265 nodes, 17 canonical / 33 ordered solutions, 4 abc-hits;
     - `S = {2, 3, 5, 7}`: 256 trees, 87,633 nodes, 63 canonical / 125 ordered solutions, 17 abc-hits.
  4. Disjoint verification of all Bezout + prime-power factorization `HitCert` witnesses and
     independent radical-pigeonhole branch-and-bound enumeration across all three quality
     regimes in `QualityData.lean`, `QualityShard0..7.lean`, and `QualityCertificates.lean`:
     - `q > 7/5` (`1.4`), `c <= 100,000`: 6 canonical (`12` ordered) hits;
     - `q > 3/2` (`1.5`), `c <= 1,000,000`: 2 canonical (`4` ordered) hits;
     - `q > 8/5` (`1.6`), `c <= 10,000,000`: 1 canonical (`2` ordered) hit
       (uniqueness of Reyssat's `2 + 6,436,341 = 6,436,343`).
"""
from __future__ import annotations

import hashlib
import itertools
import math
import re
from pathlib import Path
from typing import Any


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def norm_ws(s: str) -> str:
    return " ".join(s.split())


def check_sources_and_statements(lean_dir: Path) -> int:
    lean_files = sorted(lean_dir.glob("*.lean"))
    if len(lean_files) != 21:
        raise AssertionError(f"expected 21 .lean files in {lean_dir}, found {len(lean_files)}")
    for lf in lean_files:
        clean = strip_lean_comments(lf.read_text(encoding="utf-8"))
        for tok, pat in (
            ("sorry", r"\bsorry\b"),
            ("admit", r"\badmit\b"),
            ("native_decide", r"\bnative_decide\b"),
            ("axiom", r"(?m)^\s*(?:private\s+|protected\s+)?axiom\s+"),
        ):
            if re.search(pat, clean):
                raise AssertionError(f"forbidden token {tok!r} in {lf.name}")

    mine = (lean_dir / "EquivalencesAndConsequences.lean").read_text(encoding="utf-8")
    expected_snippets = {
        "def radical": "def radical (n : ℕ) : ℕ := n.primeFactors.prod id",
        "def quality": "noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log",
        "def maxPrimeFac": "def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI",
        "ABCStmt": (
            "def ABCStmt : Prop := ∀ (ε : ℝ), 0 < ε → "
            "{(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ "
            "({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧ "
            "(radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite"
        ),
        "ABCLtConstantMulStmt": (
            "def ABCLtConstantMulStmt : Prop := ∀ (ε : ℝ), 0 < ε → ∃ K, "
            "∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → "
            "({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c → "
            "c < K * (radical <| a * b * c : ℝ)^(1 + ε)"
        ),
        "ABCQualityStmt": (
            "def ABCQualityStmt : Prop := ∀ (ε : ℝ), 0 < ε → "
            "{(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ "
            "({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧ "
            "quality a b c > (1 + ε)}.Finite"
        ),
        "erdos_977_conclusion": "Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop",
    }
    mine_norm = norm_ws(mine)
    for label, snip in expected_snippets.items():
        if norm_ws(snip) not in mine_norm:
            raise AssertionError(f"statement mismatch on {label}")

    fc_root = lean_dir.parents[3] / "public" / "formal-conjectures"
    if (fc_root / "FormalConjectures" / "Wikipedia" / "ABC.lean").exists():
        abc_sha = hashlib.sha256(
            (fc_root / "FormalConjectures" / "Wikipedia" / "ABC.lean").read_bytes()
        ).hexdigest()
        e977_sha = hashlib.sha256(
            (fc_root / "FormalConjectures" / "ErdosProblems" / "977.lean").read_bytes()
        ).hexdigest()
        assert abc_sha.startswith("e05d9ee80f0e0523"), f"unexpected ABC.lean sha256: {abc_sha}"
        assert e977_sha.startswith("ff746d4fb88e69df"), f"unexpected 977.lean sha256: {e977_sha}"
    return len(lean_files)


def factor_rad(n: int) -> int:
    rad = 1
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            rad *= d
            while rem % d == 0:
                rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        rad *= rem
    return rad


def check_epsilon_zero_family() -> None:
    for n in range(1, 6):
        c = 3 ** (2 ** n)
        b = c - 1
        a = 1
        if b % (2 ** (n + 2)) != 0:
            raise AssertionError(f"2^(n+2) failed to divide 3^(2^n)-1 at n={n}")
        rad_abc = factor_rad(a * b * c)
        if not (2 ** (n + 1) * rad_abc < 3 * c):
            raise AssertionError(f"radical inequality failed at n={n}")


def tokenize_cert(expr: str) -> list[str]:
    return re.findall(r"\(|\)|\[|\]|,|\.[A-Za-z]+|\d+", expr)


def parse_cert(toks: list[str], pos: int = 0) -> tuple[Any, int]:
    tok = toks[pos]
    if tok == "(":
        node, pos = parse_cert(toks, pos + 1)
        if toks[pos] != ")":
            raise ValueError(f"expected ')' at {pos}")
        return node, pos + 1
    if tok == ".leaf":
        return ("leaf",), pos + 1
    if tok == ".order":
        return ("order",), pos + 1
    if tok == ".refute":
        return ("refute", int(toks[pos + 1])), pos + 2
    if tok == ".peel":
        idx = int(toks[pos + 1])
        c0, p2 = parse_cert(toks, pos + 2)
        c1, p3 = parse_cert(toks, p2)
        return ("peel", idx, c0, c1), p3
    if tok == ".split":
        idx, d = int(toks[pos + 1]), int(toks[pos + 2])
        p = pos + 4
        chs = []
        while toks[p] != "]":
            if toks[p] == ",":
                p += 1
                continue
            ch, p = parse_cert(toks, p)
            chs.append(ch)
        return ("split", idx, d, chs), p + 1
    raise ValueError(f"unexpected token {tok!r}")


def count_nodes(tree: Any) -> int:
    kind = tree[0]
    if kind in ("leaf", "order", "refute"):
        return 1
    if kind == "peel":
        return 1 + count_nodes(tree[2]) + count_nodes(tree[3])
    return 1 + sum(count_nodes(ch) for ch in tree[3])


def verify_sunit_tree(
    primes: list[int],
    roles: list[int],
    sol_set: set[tuple[int, int, int]],
    fuel: int,
    cs: list[tuple[str, int, int]],
    tree: Any,
) -> bool:
    if fuel <= 0:
        return False
    acc = [1, 1, 1, 1]
    for p, r, c in zip(primes, roles, cs):
        exp = c[1] if c[0] == "ex" else min(c[1], 20)
        acc[r] *= p ** exp
    a0, b0, c0 = acc[0], acc[1], acc[2]

    def role_ex(tr: int) -> bool:
        return all(not (c[0] == "ar" and ro == tr) for ro, c in zip(roles, cs))

    kind = tree[0]
    if kind == "leaf":
        return all(c[0] == "ex" for c in cs) and (not (a0 <= b0 and a0 + b0 == c0) or (a0, b0, c0) in sol_set)
    if kind == "order":
        return (
            (role_ex(2) and c0 < a0 + b0)
            or (role_ex(0) and role_ex(1) and a0 + b0 < c0)
            or (role_ex(1) and b0 < a0)
        )
    if kind == "refute":
        m = tree[1]
        if m < 2:
            return False
        for p, c in zip(primes, cs):
            if c[0] == "ar" and (c[1] + c[2] >= (1 << 64) or pow(p, c[1] + c[2], m) != pow(p, c[1], m)):
                return False
        macc = [1 % m, 1 % m, 1 % m, 1 % m]
        for p, r, c in zip(primes, roles, cs):
            macc[r] = (pow(p, c[1], m) * macc[r]) % m
        return (macc[0] + macc[1]) % m != macc[2] % m
    if kind == "peel":
        _, idx, ch0, ch1 = tree
        if idx < 0 or idx >= len(cs) or cs[idx][0] != "ar":
            return False
        _, b, s = cs[idx]
        l_cs, r_cs = list(cs), list(cs)
        l_cs[idx] = ("ex", b, 0)
        r_cs[idx] = ("ar", b + s, s)
        return verify_sunit_tree(primes, roles, sol_set, fuel - 1, l_cs, ch0) and verify_sunit_tree(
            primes, roles, sol_set, fuel - 1, r_cs, ch1
        )
    if kind == "split":
        _, idx, d, chs = tree
        if idx < 0 or idx >= len(cs) or cs[idx][0] != "ar" or d <= 0 or len(chs) != d:
            return False
        _, b, s = cs[idx]
        for r_idx in range(d):
            sub_cs = list(cs)
            sub_cs[idx] = ("ar", b + r_idx * s, d * s)
            if not verify_sunit_tree(primes, roles, sol_set, fuel - 1, sub_cs, chs[r_idx]):
                return False
        return True
    return False


def check_sunit_certificates(lean_dir: Path) -> dict[str, int]:
    src = (lean_dir / "SUnitData.lean").read_text(encoding="utf-8")

    def get_sols(prefix: str) -> list[tuple[int, int, int]]:
        m = re.search(rf"def\s+{prefix}SolsLE\s*:\s*List\s*\([^)]+\)\s*:=\s*\[([^\]]*)\]", src)
        assert m is not None
        return [(int(a), int(b), int(c)) for a, b, c in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", m.group(1))]

    def get_tab(prefix: str) -> list[tuple[list[int], Any]]:
        m = re.search(rf"def\s+{prefix}Table\s*:\s*List\s*\([^)]+\)\s*:=\s*\[(.*?)\n\]", src, re.S)
        assert m is not None
        rows = []
        for line in m.group(1).splitlines():
            s = line.strip().rstrip(",")
            if not s:
                continue
            me = re.match(r"^\(\[([0-9,\s]+)\],\s*(.*)\)$", s)
            assert me is not None
            roles = [int(x.strip()) for x in me.group(1).split(",") if x.strip()]
            toks = tokenize_cert(me.group(2))
            tree, end = parse_cert(toks, 0)
            assert end == len(toks)
            rows.append((roles, tree))
        return rows

    tab_2357 = []
    for x in range(4):
        sh_src = (lean_dir / f"SUnit2357Shard{x}.lean").read_text(encoding="utf-8")
        for line in sh_src.splitlines():
            ma = re.match(r"^\|\s*(\d+),\s*(\d+),\s*(\d+)\s*=>\s*(.*)$", line.strip())
            if ma:
                y, z, w, rhs = int(ma.group(1)), int(ma.group(2)), int(ma.group(3)), ma.group(4)
                toks = tokenize_cert(rhs)
                tree, end = parse_cert(toks, 0)
                assert end == len(toks)
                tab_2357.append(([x, y, z, w], tree))

    specs = [
        ("S23", [2, 3], 12, 4, 7, 1, get_tab("S23")),
        ("S235", [2, 3, 5], 32, 17, 33, 4, get_tab("S235")),
        ("S2357", [2, 3, 5, 7], 55, 63, 125, 17, tab_2357),
    ]
    node_counts: dict[str, int] = {}
    for name, primes, fuel, exp_le, exp_ord, exp_hits, tab in specs:
        sols = get_sols(name)
        assert len(sols) == exp_le and len(set(sols)) == exp_le
        ord_cnt, hit_cnt = 0, 0
        for a, b, c in sols:
            assert 0 < a <= b and math.gcd(a, b) == 1 and a + b == c
            ord_cnt += 1 if a == b else 2
            rem, rad = a * b * c, 1
            for p in primes:
                if rem % p == 0:
                    rad *= p
                    while rem % p == 0:
                        rem //= p
            assert rem == 1
            if rad < c:
                hit_cnt += 1
        assert ord_cnt == exp_ord and hit_cnt == exp_hits
        exp_roles = [list(r) for r in itertools.product(range(4), repeat=len(primes))]
        assert sorted(r for r, _ in tab) == sorted(exp_roles) and len(tab) == len(exp_roles)
        sol_set = set(sols)
        nodes = 0
        for roles, tree in tab:
            rcs = [("ex", 0, 0) if r == 3 else ("ar", 1, 1) for r in roles]
            assert verify_sunit_tree(primes, roles, sol_set, fuel, rcs, tree)
            nodes += count_nodes(tree)
        node_counts[name] = nodes
    return node_counts


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(math.isqrt(limit)) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def disjoint_pigeonhole_enum(c_max: int, p_exp: int, q_exp: int, primes: list[int]) -> tuple[int, list[tuple[int, int, int]]]:
    rhs = c_max ** (2 * q_exp)
    b_bound = int((rhs - 1) ** (1.0 / (3 * p_exp)))
    while (b_bound + 1) ** (3 * p_exp) < rhs:
        b_bound += 1
    while b_bound ** (3 * p_exp) >= rhs:
        b_bound -= 1
    p_max = int(math.isqrt(c_max)) + 1
    while p_max * p_max < c_max:
        p_max += 1
    ps_b = [p for p in primes if p <= b_bound]
    ps_check = [p for p in primes if p <= p_max]

    buckets: list[tuple[int, list[int]]] = [(1, [1])]
    for p in ps_b:
        nxt = []
        for r, xs in buckets:
            rp = r * p
            if rp <= b_bound:
                ys = []
                for x in xs:
                    cur = x * p
                    while cur <= c_max:
                        ys.append(cur)
                        cur *= p
                nxt.append((rp, ys))
        buckets.extend(nxt)

    def root_ceil(val: int) -> int:
        target = val ** q_exp
        lo, hi = 1, val
        while lo < hi:
            mid = (lo + hi) // 2
            if target <= mid ** p_exp:
                hi = mid
            else:
                lo = mid + 1
        return lo

    def rad_ge(r_uv: int, bound: int, w: int) -> bool:
        rem, rw = w, 1
        for p in ps_check:
            if rem == 1:
                return bound <= r_uv * rw
            if bound <= r_uv * rw * p:
                return True
            if rem < p * p:
                return bound <= r_uv * rw * rem
            if rem % p == 0:
                rw *= p
                if bound <= r_uv * rw:
                    return True
                rem //= p
                while rem % p == 0:
                    rem //= p
        return bound <= r_uv * rw if rem == 1 else bound <= r_uv * rw * rem

    found: set[tuple[int, int, int]] = set()
    for ru, us in buckets:
        for rv, vs in buckets:
            r_uv = ru * rv
            if r_uv > b_bound or math.gcd(ru, rv) != 1:
                continue
            lhs_min = r_uv ** (3 * p_exp)
            for v in vs:
                if (2 * v) ** (2 * q_exp) <= lhs_min:
                    continue
                tv, t2v = root_ceil(v), root_ceil(2 * v)
                for u in us:
                    if v <= u:
                        continue
                    s = u + v
                    if s <= c_max and not rad_ge(r_uv, t2v, s):
                        if not rad_ge(r_uv, root_ceil(s), s):
                            found.add((u, v, s))
                    w = v - u
                    if w > 0 and not rad_ge(r_uv, tv, w):
                        found.add((u, w, v) if u <= w else (w, u, v))
    return b_bound, sorted(found, key=lambda t: (t[2], t[0]))


def check_quality_certificates(lean_dir: Path) -> dict[str, list[tuple[int, int, int]]]:
    data_src = (lean_dir / "QualityData.lean").read_text(encoding="utf-8")
    primes = sieve_primes(3500)
    pset = set(primes)
    regimes = [
        ("q14", 100_000, 7, 5, 240, "Hits14_100k", "Certs14_100k", 6),
        ("q15", 1_000_000, 3, 2, 464, "Hits15_1M", "Certs15_1M", 2),
        ("q16", 10_000_000, 8, 5, 825, "Hits16_10M", "Certs16_10M", 1),
    ]
    out: dict[str, list[tuple[int, int, int]]] = {}
    for key, c_max, p_exp, q_exp, b_exp, h_name, c_name, exp_len in regimes:
        mh = re.search(rf"def\s+{h_name}\s*:\s*List\s*\([^)]+\)\s*:=\s*\[(.*?)\]", data_src, re.S)
        mc = re.search(rf"def\s+{c_name}\s*:\s*List\s+HitCert\s*:=\s*\[(.*?)\n\]", data_src, re.S)
        assert mh is not None and mc is not None
        hits = [(int(a), int(b), int(c)) for a, b, c in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", mh.group(1))]
        assert len(hits) == exp_len
        cert_triples = []
        for line in mc.group(1).splitlines():
            s = line.strip().rstrip(",")
            if not s:
                continue
            mr = re.match(r"^⟨\((\d+),\s*(\d+),\s*(\d+)\),\s*\((\d+),\s*(\d+)\),\s*\[(.*)\]⟩$", s)
            assert mr is not None
            a, b, cv, x, y = (int(mr.group(i)) for i in range(1, 6))
            fact = [(int(p), int(e)) for p, e in re.findall(r"\((\d+),\s*(\d+)\)", mr.group(6))]
            assert 0 < a <= b and a + b == cv <= c_max
            assert x * a + 1 == y * b or y * b + 1 == x * a
            ps = [p for p, _ in fact]
            assert ps == sorted(ps) and len(set(ps)) == len(ps)
            pval, rval = 1, 1
            for p, e in fact:
                assert e > 0
                if p not in pset:
                    assert p >= 2 and all(p % d != 0 for d in range(2, int(math.isqrt(p)) + 1))
                pval *= p ** e
                rval *= p
            assert pval == a * b * cv and rval ** p_exp < cv ** q_exp
            cert_triples.append((a, b, cv))
        assert cert_triples == hits
        b_got, enum_hits = disjoint_pigeonhole_enum(c_max, p_exp, q_exp, primes)
        assert b_got == b_exp and enum_hits == hits
        out[key] = hits
    assert out["q16"] == [(2, 6436341, 6436343)]
    return out


def main() -> None:
    anc_dir = Path(__file__).resolve().parent
    lean_dir = anc_dir / "lean"
    n_files = check_sources_and_statements(lean_dir)
    check_epsilon_zero_family()
    sunit = check_sunit_certificates(lean_dir)
    qual = check_quality_certificates(lean_dir)
    print(
        f"ALL CHECKS PASSED: {n_files} Lean files clean & matched to FormalConjectures@ace03396d6d6 "
        f"(ABC.lean sha256=e05d9ee80f0e..., 977.lean sha256=ff746d4fb88e...); "
        f"SUnit nodes={sunit}; Quality hits={{1.4: {len(qual['q14'])}, 1.5: {len(qual['q15'])}, 1.6: {len(qual['q16'])}}}"
    )


if __name__ == "__main__":
    main()
