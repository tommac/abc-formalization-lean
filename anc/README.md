# Ancillary Files: Formalizing Equivalences, Sharpness, and Certified Searches Around the *abc* Conjecture in Lean 4

- `lean/`: Standalone Lean 4.35.0 + Mathlib v4.35.0 package `AbcFormalProofs` (21 `.lean`
  modules, 5,566 lines, `certgen/` certificate generators, `AxiomAudit.lean`, and saved
  `AxiomAudit-output.txt`). See `lean/README.md` for build and audit instructions.
- `verify_abc_suite.py`: Standalone Python 3 verification suite (standard library only) that
  independently checks trust-token hygiene across all 21 Lean files, exact statement parity with
  `FormalConjectures`, the `epsilon = 0` counterexample family `(1, 3^(2^n) - 1, 3^(2^n))`,
  all 336 unbounded-`c` `S`-unit congruence/order certificate trees (`{2,3}`, `{2,3,5}`,
  `{2,3,5,7}`), and disjoint radical-pigeonhole enumeration across all three high-quality
  regimes (`q > 7/5` up to `10^5`, `q > 3/2` up to `10^6`, and uniqueness of Reyssat's
  `2 + 6,436,341 = 6,436,343` at `q > 8/5` up to `10^7`).

## Quick Check (Python 3, ~2 seconds)

```bash
python3 verify_abc_suite.py
python3 lean/scripts/check_axioms.py lean/AxiomAudit.lean lean/AxiomAudit-output.txt
```
