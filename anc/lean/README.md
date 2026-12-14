# Lean proofs and audit

The 28 project modules use Lean 4.35.0 and Mathlib v4.35.0. The exact revisions are in `lean-toolchain` and `lake-manifest.json`. Start in this directory in a clean extracted copy. No project build products are shipped.

## Main result only

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build InfiniteSupport
printf '%s\n' 'import InfiniteSupport' '#check ABC.SUnit.exists_infinite2357' '#print axioms ABC.SUnit.exists_infinite2357' | lake env lean --stdin
```

This target needs the original fixed-support list and the new congruence certificates. It is independent of the bounded quality shards. Mathlib's `Nat.exists_prime_gt_modEq_one` supplies primes in the residue class of one. The proof chooses each next prime above the previous one, requiring congruence to one modulo the product of the detecting modulus and the preceding term's factorial.

## All project modules and a fresh audit

```sh
set -e
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean AxiomAudit.lean > fresh.txt
python3 -B scripts/check_axioms.py AxiomAudit.lean fresh.txt
```

The checker requires exactly 50 distinct declarations and exactly one matching report per declaration in source order. It accepts only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The saved `AxiomAudit-output.txt` is a record of the earlier run. The command above reads fresh output. Building the eight bounded-search shards with `decide +kernel` can be memory intensive.

Another route, from the package root after `lake exe cache get`, is `python3 -B -u replay.py`. By default this compiles every project module from source into a temporary directory with two workers. It checks the dependency revisions, produces fresh axiom output and exports the types and lists. A first optional argument supplies a different prebuilt dependency directory. A second argument explicitly requests reuse of the eight quality shards from an existing project build. The latter mode compares the shard, checker and data sources and the locks before copying the objects. Source equality alone cannot certify the contents of a compiled object. The saved [replay log](../../evidence/replay.txt) records this partial mode.

## Proof map

| Files | What to inspect |
|---|---|
| [SUnitCore](SUnitCore.lean), [SUnitData](SUnitData.lean), `SUnit2357Shard0–3`, [SUnitCertificates](SUnitCertificates.lean) | Decomposition, periodic exponents, capped inequalities, the original three complete classifications and hit lists |
| [Detection](Detection.lean) and `DetectionShard0–3` | Detection by congruence without any order exclusions, soundness by induction, four checked groups of 64 roots each |
| [Transfer](Transfer.lean) | `Supported`, `Detects`, removal of outside factors, least new prime argument |
| [InfiniteSupport](InfiniteSupport.lean) | `detects2357`, `extended2357_iff`, `infinite_chain`, `exists_infinite2357` |
| [EquivalencesAndConsequences](EquivalencesAndConsequences.lean), [EpsilonZeroCounterexamples](EpsilonZeroCounterexamples.lean) | Benchmark formulations, conditional deductions and failure at nonpositive epsilon |
| [QualityCore](QualityCore.lean), [QualityData](QualityData.lean), `QualityShard0–7`, [QualityCertificates](QualityCertificates.lean) | Radical pair coverage, 24 shard checks, checked witnesses and bounded classifications |
| [AxiomAudit](AxiomAudit.lean) | All named audit requests |

The generators under `certgen/` write Lean sources. Rebuilding the proofs needs only the included sources. The five-prime detection calculation, valuation proof and analytic results are outside this Lean development.
