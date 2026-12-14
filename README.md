# Congruence certificates and infinite prime supports for the S-unit equation

Tom Maciejewski · Revision of certXiv 2612.00031 · December 13, 2026

[Revised paper](paper.pdf)

The integer abc conjecture remains open. This paper asks when a set of primes can be enlarged without adding a single primitive solution of a + b = c. All added primes may be chosen above any prescribed cutoff. There is no height cutoff on a, b or c in the main result.

## What can be checked

| Result | Evidence | Scope |
|---|---|---|
| A congruence forces equality for pairwise coprime positive integers supported on 2, 3, 5, 7 | Lean `detects2357` and a separate finite partition | All exponents |
| Infinitely many primes above any prescribed cutoff can be added simultaneously, retaining all 63 canonical solutions and 17 abc-hits | Lean `exists_infinite2357`, `S2357_iff` and `abc_hits_2357` | Specially chosen new primes |
| Adding 11 to the starting support gives a different detecting modulus, 190 canonical solutions and 39 hits | Exact Python finite partition in Appendix A | All exponents, outside Lean |
| Support prime valuations of the moduli are necessary | Proposition 2.2 and Table 2 | No global minimum modulus claim |
| Counting simultaneous extensions and building a denser infinite set | Theorem 1.3, Sections 4–5 | Analytic proof, outside Lean |
| A density-one comparison for arbitrary finite starting sets | Proposition 6.1 | Conditional on the stated external height bound in the full range |

The finite lists and bounded numerical results were known. No priority claim is made. The ordinary mathematical arguments require expert review. The manuscript discloses AI assistance.

## Quick replay

Use a clean extracted copy and Python 3.9 or newer with assertions enabled. From this directory, the commands below require only the standard library. They use the three included upstream snapshots. The second command checks both CSVs without rewriting them. The hosted TCB-2 manifest runs these Python checks. It does not claim a hosted Lean kernel replay.

```sh
python3 -B anc/verify_abc_suite.py
python3 -B anc/finite_states.py --check
python3 -B anc/ratio_weights.py
python3 -B anc/chain.py
python3 -B anc/test_audit.py
```

The expected counts for the three bounded quality searches are 6, 2 and 1. The partition calculations finish with 63 and 190 canonical triples. See [the computational guide](anc/README.md) for the remaining checks.

## Rebuild the new Lean result

With Elan, Git and the pinned Lean 4.35.0 toolchain available, begin at the package root. The first command inside the Lean directory fetches dependencies and their build cache. The focused target omits the large bounded quality calculations. To see the theorem's type and axioms directly, run the final command after building.

```sh
cd anc/lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build InfiniteSupport
printf '%s\n' 'import InfiniteSupport' '#check ABC.SUnit.exists_infinite2357' '#print axioms ABC.SUnit.exists_infinite2357' | lake env lean --stdin
```

For a source rebuild of **all** 28 project modules, use a clean extracted copy. This takes substantially more time and memory. Run from the package root. The script writes fresh axiom and type reports to `evidence/`.

```sh
(cd anc/lean && lake exe cache get)
python3 -B -u replay.py > evidence/replay-new.txt
```

See [the Lean guide](anc/lean/README.md) for a second route via Lake. [The recorded replay](evidence/replay.txt) rebuilt 20 project modules, including all seven new ones. It reused eight previously compiled, source-matched quality shards. Their compiled objects are an extra trust assumption for the bounded quality results. The [separate Lake build](evidence/focused-build.txt) compiled the infinite extension result from source without any of them. The log includes module-system migration warnings and the final theorem type and axioms.

## Evidence and provenance

- The [type report](evidence/types-and-lists.txt) includes all 50 named declarations, the 24 bounded shard obligations, the modulus, support predicates and nine list definitions. [Axiom output](evidence/axioms.txt) and [negative controls](evidence/audit-controls.txt) document the audit.
- [Finite partition transcript](evidence/finite-states.txt) and the [four-prime](evidence/solutions-4.csv) and [five-prime](evidence/solutions-5.csv) tables give every canonical solution. Each CSV records the radical and a hit flag.
- [Tree generator](evidence/detection-trees.txt), [prime witnesses](evidence/chain.txt) and [ratio weights](evidence/ratio-weights.txt) document the auxiliary calculations.
- [Independent enumeration](evidence/enumeration.txt) and [statement comparison](evidence/statements.txt) cover the earlier results. The latter checks selected text against three pinned Git objects.
- The baseline is [certXiv 2612.00031 v2 at commit 1b3228f5f3eb](https://github.com/tommac/abc-formalization-lean/tree/1b3228f5f3ebdcabf5f9c7586f4436cd8bb75547). The original PDF has SHA-256 `1b9e2f20f9d463070904d2a5ad6112e6e4d552172c8f2b9be132327072b81b60`. The baseline repository and DOI refer to the earlier version.
- Compile [paper.tex](paper.tex) with `tectonic paper.tex`. Check the source archive using `shasum -a 256 -c SHA256SUMS` before regeneration.

The [CC BY 4.0 license](LICENSE) covers the manuscript. The [MIT license](LICENSE-CODE) covers the project code. The [upstream snapshots](anc/upstream/README.md) retain their Apache 2.0 license. Lean, Mathlib and compiled objects are excluded from this archive.
