import EquivalencesAndConsequences

/-!
# Counterexamples to the *abc* Conjecture at `ε = 0` (and all `ε ≤ 0`)

This file proves in Lean 4 (without `sorry` or non-standard axioms) why the hypothesis `0 < ε` in
the *abc* conjecture cannot be weakened to `0 ≤ ε`:

1. **2-adic Lifting-the-Exponent (`two_pow_add_two_dvd_three_pow_two_pow_sub_one`)**:
   For every `n ≥ 1`, `2 ^ (n + 2) ∣ 3 ^ (2 ^ n) - 1`.

2. **Submultiplicativity of `radical` (`radical_mul_le`)** and **quantitative radical collapse
   (`three_pow_two_pow_radical_bound`)**:
   For `a = 1`, `b = 3 ^ (2 ^ n) - 1`, `c = 3 ^ (2 ^ n)` (`n ≥ 1`),
   `2 ^ (n + 1) * radical (a * b * c) < 3 * c`.
   Consequently `c / rad(abc) > 2 ^ (n + 1) / 3 → ∞` as `n → ∞`.

3. **Failure of all three `FormalConjectures/Wikipedia/ABC.lean` formulations at `ε = 0`**
   (and for every `ε ≤ 0`):
   - `infinite_counterexamples_at_zero`: infinitely many pairwise coprime positive triples with
     `a + b = c` and `radical (a * b * c) < c` (`quality a b c > 1`).
   - `infinite_counterexamples_of_nonpos`: for every `ε ≤ 0`, the exceptional set at `1 + ε`
     is infinite (establishing sharpness of the exponent `1`, i.e., `limsup q(a,b,c) ≥ 1`).
   - `not_abc_at_zero`, `not_quality_at_zero`, and `not_lt_constant_mul_at_zero`: all three
     variants in `ABC.lean` are false at `ε = 0`.
-/

namespace ABC

/-! ### Submultiplicativity and small values of `radical` -/

theorem radical_two : radical 2 = 2 := by
  rw [radical, Nat.Prime.primeFactors (by decide), Finset.prod_singleton, id]

theorem radical_three : radical 3 = 3 := by
  rw [radical, Nat.Prime.primeFactors (by decide), Finset.prod_singleton, id]

/-- The radical is submultiplicative on positive integers: `rad(m * n) ≤ rad(m) * rad(n)`. -/
theorem radical_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    radical (m * n) ≤ radical m * radical n := by
  unfold radical
  rw [Nat.primeFactors_mul hm.ne' hn.ne']
  have hinter_pos : 1 ≤ ∏ p ∈ m.primeFactors ∩ n.primeFactors, id p := by
    refine Finset.one_le_prod fun p hp => ?_
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos
  have hunion := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := id)
  calc
    ∏ p ∈ m.primeFactors ∪ n.primeFactors, id p
        ≤ (∏ p ∈ m.primeFactors ∪ n.primeFactors, id p) *
            (∏ p ∈ m.primeFactors ∩ n.primeFactors, id p) :=
      Nat.le_mul_of_pos_right _ hinter_pos
    _ = (∏ p ∈ m.primeFactors, id p) * (∏ p ∈ n.primeFactors, id p) := hunion

/-! ### 2-adic valuation of `3 ^ (2 ^ n) - 1` -/

private lemma two_dvd_three_pow_add_one (k : ℕ) : 2 ∣ 3 ^ k + 1 := by
  have hmod : 3 ^ k % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- For every `n ≥ 1`, `2 ^ (n + 2)` divides `3 ^ (2 ^ n) - 1`. -/
theorem two_pow_add_two_dvd_three_pow_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n + 2) ∣ 3 ^ (2 ^ n) - 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k _hk ih =>
    set X : ℕ := 3 ^ (2 ^ k)
    have hX_eq : 3 ^ (2 ^ (k + 1)) - 1 = (X + 1) * (X - 1) := by
      have hpow : 3 ^ (2 ^ (k + 1)) = X ^ 2 := by
        dsimp [X]
        rw [pow_succ, pow_mul]
      rw [hpow]
      simpa using Nat.sq_sub_sq X 1
    rw [hX_eq, show k + 1 + 2 = 1 + (k + 2) by omega, pow_add, pow_one]
    exact mul_dvd_mul (two_dvd_three_pow_add_one (2 ^ k)) ih

/-! ### Quantitative radical bound for `(1, 3 ^ (2 ^ n) - 1, 3 ^ (2 ^ n))` -/

/-- Explicit witness triple `(1, 3 ^ (2 ^ n) - 1, 3 ^ (2 ^ n))`. -/
def expTriple (n : ℕ) : ℕ × ℕ × ℕ :=
  (1, 3 ^ (2 ^ n) - 1, 3 ^ (2 ^ n))

theorem expTriple_basic (n : ℕ) :
    0 < (expTriple n).1 ∧
    0 < (expTriple n).2.1 ∧
    0 < (expTriple n).2.2 ∧
    ({(expTriple n).1, (expTriple n).2.1, (expTriple n).2.2} : Set ℕ).Pairwise Nat.Coprime ∧
    (expTriple n).1 + (expTriple n).2.1 = (expTriple n).2.2 := by
  dsimp [expTriple]
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have h3_ge : 3 ≤ 3 ^ (2 ^ n) := by
    calc
      3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h2n_pos
  have hb_pos : 0 < 3 ^ (2 ^ n) - 1 := by omega
  have hc_pos : 0 < 3 ^ (2 ^ n) := by omega
  have habc : 1 + (3 ^ (2 ^ n) - 1) = 3 ^ (2 ^ n) := by omega
  have hcop : ({1, 3 ^ (2 ^ n) - 1, 3 ^ (2 ^ n)} : Set ℕ).Pairwise Nat.Coprime := by
    have h1 : Nat.Coprime 1 (3 ^ (2 ^ n) - 1) := Nat.coprime_one_left _
    have h2 : Nat.Coprime 1 (3 ^ (2 ^ n)) := Nat.coprime_one_left _
    have h3 : Nat.Coprime (3 ^ (2 ^ n) - 1) (3 ^ (2 ^ n)) := by
      have heq : 3 ^ (2 ^ n) = (3 ^ (2 ^ n) - 1) + 1 := by omega
      rw [heq]
      simp
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact h1
    · exact h2
    · exact h1.symm
    · exact (huv rfl).elim
    · exact h3
    · exact h2.symm
    · exact h3.symm
    · exact (huv rfl).elim
  exact ⟨zero_lt_one, hb_pos, hc_pos, hcop, habc⟩

/-- Quantitative radical collapse: for every `n ≥ 1`,
`2 ^ (n + 1) * rad(1 * (3 ^ (2 ^ n) - 1) * 3 ^ (2 ^ n)) < 3 * 3 ^ (2 ^ n)`. -/
theorem three_pow_two_pow_radical_bound {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n + 1) * radical (1 * (3 ^ (2 ^ n) - 1) * 3 ^ (2 ^ n)) < 3 * 3 ^ (2 ^ n) := by
  set b : ℕ := 3 ^ (2 ^ n) - 1
  set c : ℕ := 3 ^ (2 ^ n)
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hc_ge9 : 9 ≤ c := by
    dsimp [c]
    calc
      9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h2n_ge2
  have hb_pos : 0 < b := by dsimp [b]; omega
  have hc_pos : 0 < c := by omega
  obtain ⟨q, hq_eq⟩ := two_pow_add_two_dvd_three_pow_two_pow_sub_one hn
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by
    rw [hq0, mul_zero] at hq_eq
    dsimp [b] at hb_pos
    omega
  have hrad_c : radical c = 3 := by
    dsimp [c]
    rw [radical_pow (by positivity), radical_three]
  have hrad_2pow : radical (2 ^ (n + 2)) = 2 := by
    rw [radical_pow (by omega), radical_two]
  have hrad_b : radical b ≤ 2 * q := by
    dsimp [b]
    rw [hq_eq]
    calc
      radical (2 ^ (n + 2) * q) ≤ radical (2 ^ (n + 2)) * radical q :=
        radical_mul_le (by positivity) hq_pos
      _ = 2 * radical q := by rw [hrad_2pow]
      _ ≤ 2 * q := Nat.mul_le_mul_left 2 (radical_le hq_pos)
  have hrad_abc : radical (1 * b * c) ≤ 6 * q := by
    rw [one_mul]
    calc
      radical (b * c) ≤ radical b * radical c := radical_mul_le hb_pos hc_pos
      _ = radical b * 3 := by rw [hrad_c]
      _ ≤ (2 * q) * 3 := Nat.mul_le_mul_right 3 hrad_b
      _ = 6 * q := by ring
  have hmul : 2 ^ (n + 1) * (6 * q) = 3 * b := by
    dsimp [b]
    rw [hq_eq]
    ring
  have hb_lt_c : b < c := by dsimp [b, c]; omega
  calc
    2 ^ (n + 1) * radical (1 * b * c) ≤ 2 ^ (n + 1) * (6 * q) :=
      Nat.mul_le_mul_left _ hrad_abc
    _ = 3 * b := hmul
    _ < 3 * c := Nat.mul_lt_mul_of_pos_left hb_lt_c (by decide)

/-- Every `expTriple n` (`n ≥ 1`) strictly beats its radical: `rad(a * b * c) < c`. -/
theorem radical_lt_c_expTriple {n : ℕ} (hn : 1 ≤ n) :
    radical ((expTriple n).1 * (expTriple n).2.1 * (expTriple n).2.2) < (expTriple n).2.2 := by
  dsimp [expTriple]
  have hbound := three_pow_two_pow_radical_bound hn
  have h4_le : 4 ≤ 2 ^ (n + 1) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4_mul :
      4 * radical (1 * (3 ^ (2 ^ n) - 1) * 3 ^ (2 ^ n)) ≤
        2 ^ (n + 1) * radical (1 * (3 ^ (2 ^ n) - 1) * 3 ^ (2 ^ n)) :=
    Nat.mul_le_mul_right _ h4_le
  omega

/-! ### Main infinitude and refutation theorems at `ε = 0` (and all `ε ≤ 0`) -/

private lemma expTriple_succ_injective : Function.Injective (fun k : ℕ => expTriple (k + 1)) := by
  intro i j hij
  have hc_eq : 3 ^ (2 ^ (i + 1)) = 3 ^ (2 ^ (j + 1)) := congrArg (fun t => t.2.2) hij
  have h2_eq : 2 ^ (i + 1) = 2 ^ (j + 1) := Nat.pow_right_injective (by decide) hc_eq
  have hsucc_eq : i + 1 = j + 1 := Nat.pow_right_injective (by decide) h2_eq
  omega

/-- There are infinitely many pairwise coprime positive triples `(a, b, c)` with `a + b = c`
and `radical (a * b * c) < c`. -/
theorem infinite_counterexamples_at_zero :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ radical (a * b * c) < c}.Infinite := by
  refine Set.infinite_of_injective_forall_mem expTriple_succ_injective fun k => ?_
  obtain ⟨ha, hb, hc, hcop, habc⟩ := expTriple_basic (k + 1)
  exact ⟨ha, hb, hc, hcop, habc, radical_lt_c_expTriple (by omega)⟩

/-- Sharpness of the `abc` exponent `1`: for *every* `ε ≤ 0`, the exceptional set at `1 + ε`
is infinite (covering both `ε = 0` and Browkin–Brzeziński's `1 - ε'` formulation for `ε' > 0`). -/
theorem infinite_counterexamples_of_nonpos {ε : ℝ} (hε : ε ≤ 0) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Infinite := by
  refine infinite_counterexamples_at_zero.mono ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hcop, habc, hrad_lt⟩
  refine ⟨ha, hb, hc, hcop, habc, ?_⟩
  set R : ℝ := (radical (a * b * c) : ℝ)
  have hR_one : (1 : ℝ) ≤ R := by
    have : 1 ≤ radical (a * b * c) := radical_pos (a * b * c)
    dsimp [R]
    exact_mod_cast this
  have h1 : R ^ (1 + ε) ≤ R ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR_one (by linarith)
  have hrpow_le : R ^ (1 + ε) ≤ R := by simpa [Real.rpow_one] using h1
  have hR_lt_c : R < (c : ℝ) := by dsimp [R]; exact_mod_cast hrad_lt
  exact lt_of_le_of_lt hrpow_le hR_lt_c

/-- `ABC.abc` is false at `ε = 0`. -/
theorem not_abc_at_zero :
    ¬ {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + (0 : ℝ)) < c}.Finite :=
  infinite_counterexamples_of_nonpos le_rfl

/-- `ABC.abc.variants.quality` is false at `ε = 0` (`{q(a, b, c) > 1}` is infinite). -/
theorem not_quality_at_zero :
    ¬ {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ quality a b c > (1 + (0 : ℝ))}.Finite := by
  rw [← abc_iff_quality_at 0]
  exact not_abc_at_zero

/-- `ABC.abc.variants.lt_constant_mul` is also false at `ε = 0`: the ratio `c / rad(abc)` is
unbounded across coprime positive triples `a + b = c`. -/
theorem not_lt_constant_mul_at_zero :
    ¬ ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) < K * (radical <| a * b * c : ℝ)^(1 + (0 : ℝ)) := by
  rintro ⟨K, hK⟩
  set K' : ℝ := max K 1
  have hK_le_K' : K ≤ K' := le_max_left K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  set n : ℕ := max 1 (Nat.ceil (3 * K'))
  have hn1 : 1 ≤ n := le_max_left 1 _
  obtain ⟨ha, hb, hc, hcop, habc⟩ := expTriple_basic n
  have hlt := hK (expTriple n).1 (expTriple n).2.1 (expTriple n).2.2 ha hb hc hcop habc
  dsimp [expTriple] at hlt
  rw [add_zero, Real.rpow_one] at hlt
  set R : ℝ := (radical (1 * (3 ^ (2 ^ n) - 1) * 3 ^ (2 ^ n)) : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; exact_mod_cast radical_pos _
  have hlt_K' : ((3 ^ (2 ^ n) : ℕ) : ℝ) < K' * R := by
    have hmul : K * R ≤ K' * R := mul_le_mul_of_nonneg_right hK_le_K' hR_pos.le
    linarith
  have hbound_real : (2 : ℝ) ^ (n + 1) * R < 3 * ((3 ^ (2 ^ n) : ℕ) : ℝ) := by
    dsimp [R]
    exact_mod_cast three_pow_two_pow_radical_bound hn1
  have h2pow_lt : (2 : ℝ) ^ (n + 1) * R < (3 * K') * R := by linarith
  have h2pow_lt_3K : (2 : ℝ) ^ (n + 1) < 3 * K' :=
    lt_of_mul_lt_mul_right h2pow_lt hR_pos.le
  have h3K_le_n : 3 * K' ≤ (n : ℝ) := by
    have hceil_le : Nat.ceil (3 * K') ≤ n := le_max_right 1 _
    exact le_trans (Nat.le_ceil (3 * K')) (by exact_mod_cast hceil_le)
  have hn_lt_2pow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
    have hnat : n < 2 ^ (n + 1) := lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
    exact_mod_cast hnat
  linarith

end ABC

#print axioms ABC.two_pow_add_two_dvd_three_pow_two_pow_sub_one
#print axioms ABC.three_pow_two_pow_radical_bound
#print axioms ABC.infinite_counterexamples_at_zero
#print axioms ABC.infinite_counterexamples_of_nonpos
#print axioms ABC.not_abc_at_zero
#print axioms ABC.not_quality_at_zero
#print axioms ABC.not_lt_constant_mul_at_zero
