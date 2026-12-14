# Checking the computations

Run the following from the package root in a fresh copy with Python 3.9 or later, standard library only. Assertions must be enabled. The scripts are independent of Lean except where they read plain source or a report.

| Command | Check | Expected result |
|---|---|---|
| `python3 -B anc/verify_abc_suite.py` | Scan 28 project modules, compare selected benchmark statements, check endpoint examples, replay the original trees and recompute bounded searches and witnesses | 336 trees, 90,945 nodes, 6 / 2 / 1 bounded hits |
| `python3 -B anc/finite_states.py` | Refine exact and periodic exponent classes, evaluate survivors, compare smaller lists with Lean and write the two solution CSVs | 178,510 / 4,458,553 refinements, 63 / 190 canonical triples |
| `python3 -B anc/ratio_weights.py` | Read the regenerated CSVs and compute the power-of-two weights in Section 4 | 225 / 637 |
| `python3 -B anc/chain.py` | Factor both predecessors and verify full multiplicative orders | Multipliers 2 and 27, witnesses 82 and 61 |
| `python3 -B anc/check_statements.py` | Require all three snapshot digests and match selected normalized declarations | Three definitions, three quantified variants and the factorial conclusion |
| `python3 -B anc/test_audit.py` | Exercise the saved-report parser and snapshot checks in temporary copies | Two clean inputs accepted and eight mutations rejected |
| `python3 -B anc/lean/certgen/isolation.py` | Regenerate the four detection shard sources in place | 105,724 nodes, 125 equality leaves |

Use `python3 -B anc/finite_states.py --check` for a read-only comparison with both saved tables.

The original fixed-support tree verifier and the detection calculation serve different purposes. The original trees allow order exclusions. The Lean detection proof rejects those exclusions. The Python finite partition independently tests the detection claim without consuming the Lean trees. Run the generator only on a copy, then compare the four generated files with the originals.

The statement check can also read a local Git clone. Supply its path as the single additional argument to `anc/check_statements.py`. The clone must contain revision `ace03396d6d62ed2a6e6d5bf29041c0dd6790e5f`. Matching text under documented transformations does not settle all questions about elaboration or semantic identity. The snapshots are reference data only.

See the [Lean replay instructions](lean/README.md) and [package index](../README.md) for scope and saved evidence. The Python checks do not prove the analytic estimates.
