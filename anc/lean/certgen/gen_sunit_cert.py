#!/usr/bin/env python3
"""Generate compact, bignum-free Lean 4 certificates proving exhaustive classification
of all coprime positive solutions to `a + b = c` (`a <= b`) supported on S, for
S = [2, 3], S = [2, 3, 5], and S = [2, 3, 5, 7], with NO upper bound on `c`.

Every certificate node is one of:
  - `.leaf`          all constraints exact
  - `.order`         lower/exact bounds via `valCap` (`min b 20`) violate `a <= b` or `a + b = c`
  - `.refute m`      `powMod m p (b + s) = powMod m p b` for all `.ar b s` primes, and
                     `(A0 + B0) % m != C0 % m`
  - `.peel i c0 c1`  splits `.ar b s` into `.ex b` and `.ar (b + s) s`
  - `.split i d chs` splits `.ar b s` mod `d` into `.ar (b + r * s) (d * s)` for `0 <= r < d`
"""

import json
import math
import pathlib
import sys
import time
from itertools import product

sys.setrecursionlimit(100000)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def vp(n: int, p: int):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c, n


def ord_mod(a: int, m: int) -> int:
    if m <= 1:
        return 1
    cur, k = a % m, 1
    while cur != 1:
        cur = (cur * a) % m
        k += 1
    return k


def is_7smooth(n: int) -> bool:
    for p in (2, 3, 5, 7):
        while n % p == 0:
            n //= p
    return n == 1


def build_candidate_mods():
    all_p = (2, 3, 5, 7)
    mods = set()
    for p, max_e in [(2, 16), (3, 10), (5, 7), (7, 6)]:
        for e in range(1, max_e + 1):
            mods.add(p ** e)
    for q in range(11, 40000, 2):
        if is_prime(q) and all(is_7smooth(ord_mod(p, q)) for p in all_p):
            mods.add(q)
    for p in all_p:
        for k in range(1, 25):
            val = p ** k - 1
            d = 2
            while d * d <= val and d <= 50000:
                if val % d == 0:
                    if is_prime(d) and d not in all_p:
                        mods.add(d)
                    while val % d == 0:
                        val //= d
                d += 1
            if 1 < val <= 100000 and is_prime(val) and val not in all_p:
                mods.add(val)
    cands = sorted(mods)
    info = {(p, m): (vp(m, p)[0], ord_mod(p, vp(m, p)[1])) for p in all_p for m in cands}
    return cands, info


CANDIDATE_MODS, MOD_INFO = build_candidate_mods()


def smallest_pf(n: int) -> int:
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if n % q == 0:
            return q
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1
    return n


def val_cap(c) -> int:
    return c[1] if c[0] == 'ex' else min(c[1], 20)


def role_ex(roles, cs, r: int) -> bool:
    for ro, c in zip(roles, cs):
        if c[0] == 'ar' and ro == r:
            return False
    return True


def cap_triple(S, roles, cs):
    v = [1, 1, 1, 1]
    for p, ro, c in zip(S, roles, cs):
        v[ro] *= p ** val_cap(c)
    return v[0], v[1], v[2]


def order_ok(S, roles, cs) -> bool:
    a0, b0, c0 = cap_triple(S, roles, cs)
    ex0 = role_ex(roles, cs, 0)
    ex1 = role_ex(roles, cs, 1)
    ex2 = role_ex(roles, cs, 2)
    return (ex2 and c0 < a0 + b0) or (ex0 and ex1 and a0 + b0 < c0) or (ex1 and b0 < a0)


class CertBuilder:
    def __init__(self, S):
        self.S = S
        self.nodes = 0
        self.solutions = set()
        self.max_exp = 0
        self.max_mod = 0

    def record_exps(self, cs):
        for c in cs:
            if c[0] == 'ar':
                if c[1] + c[2] > self.max_exp:
                    self.max_exp = c[1] + c[2]
            else:
                if c[1] > self.max_exp:
                    self.max_exp = c[1]

    def find_refute_mod(self, roles, cs):
        for m in CANDIDATE_MODS:
            ok = True
            for i, c in enumerate(cs):
                if c[0] == 'ar':
                    v_req, per = MOD_INFO[(self.S[i], m)]
                    if c[1] < v_req or c[2] % per != 0:
                        ok = False
                        break
            if ok:
                a = b = cc = 1
                for i, c in enumerate(cs):
                    x = pow(self.S[i], c[1], m)
                    r = roles[i]
                    if r == 0:
                        a = (a * x) % m
                    elif r == 1:
                        b = (b * x) % m
                    elif r == 2:
                        cc = (cc * x) % m
                if (a + b) % m != cc % m:
                    return m
        return None

    def build(self, roles, cs, depth=0):
        self.nodes += 1
        self.record_exps(cs)
        if depth > 90:
            raise RuntimeError(f"depth > 90 at roles={roles}, cs={cs}")

        if all(c[0] == 'ex' for c in cs):
            a, b, c = cap_triple(self.S, roles, cs)
            if a <= b and a + b == c:
                self.solutions.add((a, b, c))
            return ('leaf',)

        if order_ok(self.S, roles, cs):
            return ('order',)

        m = self.find_refute_mod(roles, cs)
        if m is not None:
            if m > self.max_mod:
                self.max_mod = m
            return ('refute', m)

        ars = [i for i, cc_i in enumerate(cs) if cc_i[0] == 'ar']
        a0, b0, c0 = cap_triple(self.S, roles, cs)
        ex2 = role_ex(roles, cs, 2)

        # Base point itself may be a genuine solution when all bases <= 20
        if all(c[1] <= 20 for c in cs) and a0 <= b0 and a0 + b0 == c0:
            i = min(ars, key=lambda j: self.S[j] ** min(cs[j][1], 20))
            return self.peel(roles, cs, i, depth)

        # If c is exact (and < 2^20, guaranteed since exact exponents <= 15), peel a or b until a0+b0 > c0
        if ex2 and any(cs[j][1] < 20 for j in ars if roles[j] in (0, 1)):
            i = max((j for j in ars if roles[j] in (0, 1) and cs[j][1] < 20), key=lambda j: self.S[j])
            return self.peel(roles, cs, i, depth)

        M_small = 1
        for mr in (8, 9, 5, 7, 13, 16, 17, 25, 27):
            if all(cs[i][1] >= MOD_INFO[(self.S[i], mr)][0] and cs[i][2] % MOD_INFO[(self.S[i], mr)][1] == 0 for i in ars):
                M_small = math.lcm(M_small, mr)

        best = None
        for m in CANDIDATE_MODS:
            req_peels = 0
            first_peel = None
            req_mult = []
            skip = False
            for i in ars:
                _, bb, s = cs[i]
                v_req, per = MOD_INFO[(self.S[i], m)]
                if bb < v_req:
                    steps = (v_req - bb + s - 1) // s
                    req_peels += steps
                    if req_peels > 12:
                        skip = True
                        break
                    if first_peel is None:
                        first_peel = i
                mult = per // math.gcd(s, per)
                if mult > 1:
                    req_mult.append((i, mult))
            if skip or (req_peels == 0 and not req_mult):
                continue
            tot = math.prod(mu for _, mu in req_mult)
            if tot > 128:
                continue
            if best is not None and best[0][0] == 0 and best[0][1] <= tot + 2 * req_peels:
                continue

            M_use = math.lcm(M_small, m)
            pushed_b = {}
            for i in ars:
                _, bb, s = cs[i]
                v_req, _ = MOD_INFO[(self.S[i], m)]
                if bb < v_req:
                    bb += ((v_req - bb + s - 1) // s) * s
                pushed_b[i] = bb

            req_map = dict(req_mult)
            fixed_v = [1, 1, 1, 1]
            for i, cc_i in enumerate(cs):
                if cc_i[0] == 'ex':
                    fixed_v[roles[i]] = (fixed_v[roles[i]] * pow(self.S[i], cc_i[1], M_use)) % M_use
                elif i not in req_map:
                    fixed_v[roles[i]] = (fixed_v[roles[i]] * pow(self.S[i], pushed_b[i], M_use)) % M_use

            tabs = [
                (roles[idx], [pow(self.S[idx], pushed_b[idx] + o * cs[idx][2], M_use) for o in range(mu)])
                for idx, mu in req_mult
            ]

            alive = 0
            for vals in product(*(tab for _, tab in tabs)):
                v0, v1, v2 = fixed_v[0], fixed_v[1], fixed_v[2]
                for (r_c, _), val_c in zip(tabs, vals):
                    if r_c == 0:
                        v0 = (v0 * val_c) % M_use
                    elif r_c == 1:
                        v1 = (v1 * val_c) % M_use
                    elif r_c == 2:
                        v2 = (v2 * val_c) % M_use
                if (v0 + v1) % M_use == v2 % M_use:
                    alive += 1
                    if alive * 2 > tot and alive > 1:
                        break

            if alive == 0:
                score = (0, tot + 2 * req_peels, m)
            elif alive == 1 and tot >= 2:
                score = (1, req_peels, -tot, m)
            elif alive * 2 <= tot:
                score = (2 + alive, tot + 2 * req_peels, m)
            else:
                continue

            if best is None or score < best[0]:
                best = (score, first_peel, req_mult)
                if score[0] == 0 and score[1] <= 3:
                    break

        if best is not None:
            _, first_peel, req_mult = best
            if first_peel is not None:
                return self.peel(roles, cs, first_peel, depth)
            i, mult = req_mult[0]
            d = smallest_pf(mult)
            return self.split(roles, cs, i, d, depth)

        i = min(ars, key=lambda j: (cs[j][1], self.S[j]))
        return self.peel(roles, cs, i, depth)

    def peel(self, roles, cs, i, depth):
        _, b, s = cs[i]
        c0 = list(cs)
        c0[i] = ('ex', b)
        c1 = list(cs)
        c1[i] = ('ar', b + s, s)
        return ('peel', i, self.build(roles, c0, depth + 1), self.build(roles, c1, depth + 1))

    def split(self, roles, cs, i, d, depth):
        _, b, s = cs[i]
        return (
            'split',
            i,
            d,
            [self.build(roles, cs[:i] + [('ar', b + r * s, d * s)] + cs[i + 1:], depth + 1) for r in range(d)],
        )


def root_cs(roles):
    return [('ex', 0) if r == 3 else ('ar', 1, 1) for r in roles]


def recheck(S, roles, sols, cs, t):
    """Exact Python mirror of Lean's `check` in `SUnitCore.lean`."""
    if t[0] == 'leaf':
        if not all(c[0] == 'ex' for c in cs):
            return False
        a, b, c = cap_triple(S, roles, cs)
        return not (a <= b and a + b == c) or (a, b, c) in sols
    if t[0] == 'order':
        return order_ok(S, roles, cs)
    if t[0] == 'refute':
        m = t[1]
        if m == 0:
            return False
        for p, c in zip(S, cs):
            if c[0] == 'ar':
                if pow(p, c[1] + c[2], m) != pow(p, c[1], m):
                    return False
        v = [1 % m, 1 % m, 1 % m, 1 % m]
        for p, ro, c in zip(S, roles, cs):
            v[ro] = (pow(p, c[1], m) * v[ro]) % m
        return (v[0] + v[1]) % m != v[2] % m
    if t[0] == 'peel':
        _, i, c0_t, c1_t = t
        if i >= len(cs) or cs[i][0] != 'ar':
            return False
        _, b, s = cs[i]
        return recheck(S, roles, sols, cs[:i] + [('ex', b)] + cs[i + 1:], c0_t) and recheck(
            S, roles, sols, cs[:i] + [('ar', b + s, s)] + cs[i + 1:], c1_t
        )
    if t[0] == 'split':
        _, i, d, chs = t
        if i >= len(cs) or cs[i][0] != 'ar' or d <= 0 or len(chs) < d:
            return False
        _, b, s = cs[i]
        return all(
            recheck(S, roles, sols, cs[:i] + [('ar', b + r * s, d * s)] + cs[i + 1:], chs[r]) for r in range(d)
        )
    return False


def depth_of(t) -> int:
    if t[0] in ('leaf', 'order', 'refute'):
        return 1
    if t[0] == 'peel':
        return 1 + max(depth_of(t[2]), depth_of(t[3]))
    return 1 + max(depth_of(c) for c in t[3])


def to_lean(t) -> str:
    if t[0] == 'leaf':
        return '.leaf'
    if t[0] == 'order':
        return '.order'
    if t[0] == 'refute':
        return f'(.refute {t[1]})'
    if t[0] == 'peel':
        return f'(.peel {t[1]} {to_lean(t[2])} {to_lean(t[3])})'
    return f'(.split {t[1]} {t[2]} [{", ".join(to_lean(c) for c in t[3])}])'


def generate_all(out_dir: pathlib.Path):
    t_start = time.time()
    # 1. Build S23 and S235 into SUnitData.lean
    data_chunks = []
    for name, S in [("S23", [2, 3]), ("S235", [2, 3, 5])]:
        bld = CertBuilder(S)
        table = []
        for roles in product(range(4), repeat=len(S)):
            rlist = list(roles)
            table.append((rlist, bld.build(rlist, root_cs(rlist))))
        sols = sorted(bld.solutions, key=lambda t: (t[2], t[0]))
        ok = all(recheck(S, r, set(sols), root_cs(r), t) for r, t in table)
        max_d = max(depth_of(t) for _, t in table)
        print(
            f"{name} S={S}: nodes={bld.nodes}, sols(a<=b)={len(sols)}, max_depth={max_d}, "
            f"max_exp={bld.max_exp}, max_mod={bld.max_mod}, recheck={ok}"
        )
        assert ok
        sol_str = ", ".join(f"({a}, {b}, {c})" for a, b, c in sols)
        lines = [
            f"/-- Ordered (`a ≤ b`) coprime solutions for S = {S} (generated). -/",
            f"def {name}SolsLE : List (ℕ × ℕ × ℕ) := [{sol_str}]",
            "",
            f"/-- Certificate table for S = {S}: one tree per role vector. -/",
            f"def {name}Table : List (List ℕ × Cert) := [",
        ]
        for k, (r, t) in enumerate(table):
            sep = "," if k + 1 < len(table) else ""
            lines.append(f"  ({r}, {to_lean(t)}){sep}")
        lines.append("]")
        data_chunks.append("\n".join(lines))

    # 2. Build S2357 and shard across 4 files by first prime's role x in {0, 1, 2, 3}
    S4 = [2, 3, 5, 7]
    bld4 = CertBuilder(S4)
    shards = {0: [], 1: [], 2: [], 3: []}
    for roles in product(range(4), repeat=4):
        rlist = list(roles)
        shards[rlist[0]].append((rlist, bld4.build(rlist, root_cs(rlist))))
    sols4 = sorted(bld4.solutions, key=lambda t: (t[2], t[0]))
    all_t4 = [item for x in range(4) for item in shards[x]]
    ok4 = all(recheck(S4, r, set(sols4), root_cs(r), t) for r, t in all_t4)
    max_d4 = max(depth_of(t) for _, t in all_t4)
    print(
        f"S2357 S={S4}: nodes={bld4.nodes}, sols(a<=b)={len(sols4)}, max_depth={max_d4}, "
        f"max_exp={bld4.max_exp}, max_mod={bld4.max_mod}, recheck={ok4}, elapsed={time.time()-t_start:.2f}s"
    )
    assert ok4
    assert bld4.max_exp < 2**64

    sol4_str = ", ".join(f"({a}, {b}, {c})" for a, b, c in sols4)
    data_chunks.append(
        f"/-- Ordered (`a ≤ b`) coprime solutions for S = [2, 3, 5, 7] (generated). -/\n"
        f"def S2357SolsLE : List (ℕ × ℕ × ℕ) := [{sol4_str}]"
    )

    header = (
        "import SUnitCore\n\n"
        "/-!\n"
        "# Generated S-unit solution lists and `{2, 3}` / `{2, 3, 5}` certificates\n"
        "(Regenerate with `python3 certgen/gen_sunit_cert.py`.)\n"
        "-/\n\n"
        "namespace ABC.SUnit\n\n"
    )
    sunit_data_txt = header + "\n\n".join(data_chunks) + "\n\nend ABC.SUnit\n"
    sunit_data_path = out_dir / "SUnitData.lean"
    if not (sunit_data_path.exists() and sunit_data_path.read_text(encoding="utf-8") == sunit_data_txt):
        sunit_data_path.write_text(sunit_data_txt, encoding="utf-8")

    # Write 4 parallel shard modules SUnit2357Shard0..3.lean so Lake checks them across 4 CPU cores!
    fuel = max_d4 + 2
    for x in range(4):
        lines = [
            "import SUnitData",
            "",
            f"/-! ### Certificate shard `role(2) = {x}` for `S = [2, 3, 5, 7]` (generated) -/",
            "",
            "namespace ABC.SUnit",
            "",
            f"def cert2357_{x} : ℕ → ℕ → ℕ → Cert",
        ]
        for r, t in shards[x]:
            _, y, z, w = r
            lines.append(f"  | {y}, {z}, {w} => {to_lean(t)}")
        lines.append("  | _, _, _ => .leaf")
        lines += [
            "",
            "set_option maxHeartbeats 4000000 in",
            f"theorem S2357_check_{x} : ∀ y < 4, ∀ z < 4, ∀ w < 4,",
            f"    check [2, 3, 5, 7] [{x}, y, z, w] S2357SolsLE {fuel} (rootCs [{x}, y, z, w])",
            f"      (cert2357_{x} y z w) = true := by",
            "  decide +kernel",
            "",
            "end ABC.SUnit",
            "",
        ]
        shard_txt = "\n".join(lines)
        shard_path = out_dir / f"SUnit2357Shard{x}.lean"
        if not (shard_path.exists() and shard_path.read_text(encoding="utf-8") == shard_txt):
            shard_path.write_text(shard_txt, encoding="utf-8")


if __name__ == "__main__":
    abc_dir = pathlib.Path(__file__).resolve().parents[1]
    generate_all(abc_dir)
