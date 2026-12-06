# Equivalences, Sharpness, and Kernel-Certified Diophantine Searches Around the $abc$ Conjecture in Lean 4

**Tom Maciejewski** · Preprint, 2026 · [Read the paper (PDF)](paper.pdf) · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24885322.svg)](https://doi.org/10.5281/zenodo.24885322)

## Abstract

The integer $abc$ conjecture of Masser and Oesterl\'e remains open, whereas key statements around its formal specification and finite or fixed-support specializations admit complete proofs. Using the verbatim definitions of the \texttt{FormalConjectures} Lean 4 benchmark (\texttt{ABC.lean}, \texttt{ErdosProblems/977.lean}) on Lean 4.35.0 and Mathlib, we formalize four groups of results without \texttt{sorry}, \texttt{native\_decide}, or extra axioms. First, we prove equivalence of all three formulations of $abc$ ($\operatorname{rad}(abc)^{1+\varepsilon} < c$ finite, $c < K_\varepsilon \operatorname{rad}(abc)^{1+\varepsilon}$, and quality $q(a,b,c) > 1+\varepsilon$ finite), deduce asymptotic Fermat's Last Theorem from $\varepsilon = 1/3$, prove from $abc$ alone that $P(n!+1) > \kappa n\log n$ for $\kappa < 1/(2\log 2)$ (giving $P(n!+1)/n \to \infty$ for Erd\H{o}s \#977), and prove the sharp Murty–Wong bound $P(n!+1) > (1-\delta)n\log n$ under Chebyshev's primorial bound. Second, via $2^{n+2} \mid (3^{2^n}-1)$, we prove $2^{n+1}\operatorname{rad}(1\cdot(3^{2^n}-1)\cdot 3^{2^n}) < 3\cdot 3^{2^n}$, giving infinite exceptional sets for all $\varepsilon \le 0$ and refuting all three formulations at $\varepsilon = 0$. Third, via periodic congruence trees with modular exponentiation and capped order bounds, we certify in Lean's kernel (\texttt{decide +kernel}) all coprime positive solutions of $a + b = c$ supported on $\{2,3\}$, $\{2,3,5\}$, and $\{2,3,5,7\}$ ($4$, $17$, and $63$ canonical solutions; $1$, $4$, and $17$ $abc$-hits) with no bound on $c$. Fourth, via a radical-pigeonhole verifier and bit-accumulator roots, we certify all coprime triples with $q > 7/5$ ($c \le 10^5$, $6$ canonical hits), $q > 3/2$ ($c \le 10^6$, $2$ hits), and $q > 8/5$ ($c \le 10^7$), proving uniqueness of Reyssat's $2 + 6{,}436{,}341 = 6{,}436{,}343$ across all $2.5 \times 10^{13}$ canonical pairs.

## What was done

- Lean 4.35.0 proofs (`EquivalencesAndConsequences.lean`, 840 lines) that the three `FormalConjectures/Wikipedia/ABC.lean` formulations (`abc`, `lt_constant_mul`, `quality`) are logically equivalent, together with conditional asymptotic Fermat's Last Theorem (from `epsilon = 1/3`) and the conditional Murty-Wong and Erdos #977 bounds on `P(n! + 1)`.
- Lifting-the-exponent formalization (`EpsilonZeroCounterexamples.lean`, 287 lines) proving `2^(n+2) | (3^(2^n) - 1)` and `2^(n+1) rad(1 * (3^(2^n) - 1) * 3^(2^n)) < 3 * 3^(2^n)`, refuting all three formulations at every `epsilon <= 0`.
- A verified bignum-free periodic congruence-tree checker (`SUnitCore.lean`, `SUnitData.lean`, `SUnit2357Shard0..3.lean`, `SUnitCertificates.lean`) certifying in Lean's kernel (`decide +kernel`) all coprime positive solutions of `a + b = c` supported on `{2,3}` (7 ordered, 1 hit), `{2,3,5}` (33 ordered, 4 hits), and `{2,3,5,7}` (125 ordered, 17 hits, 87,633 tree nodes) with no upper bound on `c`.
- A verified radical-pigeonhole branch-and-bound engine (`QualityCore.lean`, `QualityData.lean`, `QualityShard0..7.lean`, `QualityCertificates.lean`) using single-accumulator top-down bit testing (`rootFloorBits`) to certify in Lean's kernel all coprime triples with `q(a,b,c) > 7/5` up to `c <= 10^5` (6 canonical hits), `q(a,b,c) > 3/2` up to `c <= 10^6` (2 canonical hits), and `q(a,b,c) > 8/5` up to `c <= 10^7` (uniqueness of Reyssat's `2 + 6,436,341 = 6,436,343` across `5 * 10^13` pairs).
- Axiom audit (`AxiomAudit.lean`, `AxiomAudit-output.txt`) confirming that all 42 main theorems depend only on `[propext, Classical.choice, Quot.sound]`, paired with a standalone standard-library Python verifier (`anc/verify_abc_suite.py`) that re-checks all 336 S-unit trees and all three radical-pigeonhole enumerations.

## Contents

| File | What it is |
|---|---|
| [`paper.pdf`](paper.pdf) | The paper (11 pages) |
| [`paper.tex`](paper.tex) | Its LaTeX source |
| [`anc/lean/`](anc/lean/) | The 21-module Lean 4.35.0 + Mathlib v4.35.0 development (`AbcFormalProofs`, 5,566 lines), certificate generators (`certgen/`), and 42-theorem axiom audit (`AxiomAudit-output.txt`); see `anc/lean/README.md`. |
| [`anc/verify_abc_suite.py`](anc/verify_abc_suite.py) | Standalone Python 3 verification suite (standard library only; ~2 seconds) checking source hygiene, `FormalConjectures` statement parity, all 336 S-unit congruence trees, and disjoint radical-pigeonhole enumeration. |
| [`anc/verification-output.txt`](anc/verification-output.txt) | What the scripts printed when this version was built |

## Checking the computations

```bash
python3 anc/verify_abc_suite.py
```

## Citing this paper

```bibtex
@misc{maciejewski2026abclean,
  author = {Maciejewski, Tom},
  title  = {Equivalences, {Sharpness}, and {Kernel-Certified} {Diophantine} {Searches} {Around} the $abc$ {Conjecture} in {Lean} 4},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.24885322},
}
```

## Status

This is a preprint and has not been peer reviewed. If you find an error, please open an issue.

## License

The paper is licensed under [CC BY 4.0](LICENSE). The code in `anc/` is under the [MIT License](LICENSE-CODE).
