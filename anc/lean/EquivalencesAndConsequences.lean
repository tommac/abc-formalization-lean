import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Equivalences and Conditional Consequences of the *abc* Conjecture

This file establishes (without `sorry` or non-standard axioms):

1. **Equivalence of the three `formal-conjectures` formulations** in
   `FormalConjectures/Wikipedia/ABC.lean`:
   - `ABC.exceptionalSet_eq_qualitySet`: for *every* `ε : ℝ`, the exceptional triple set of
     `ABC.abc` and the quality-threshold set of `ABC.abc.variants.quality` are literally identical.
   - `ABC.abc_iff_quality_at`: pointwise equivalence at every `ε : ℝ`.
   - `ABC.abc_imp_lt_constant_mul_at` and `ABC.lt_constant_mul_half_imp_abc`: sharp quantitative
     bridge between the finiteness formulation and the global multiplicative constant formulation.
   - `ABC.abc_iff_lt_constant_mul`, `ABC.abc_iff_quality`, `ABC.lt_constant_mul_iff_quality`:
     full 3-way logical equivalence of the three formulations quantified over `ε > 0`.

2. **Conditional Asymptotic Fermat's Last Theorem**:
   - `ABC.asymptotic_flt_of_abc_one_third` and `ABC.asymptotic_flt_of_abc`: assuming `ABC.abc`
     (in fact, solely at the single parameter `ε = 1 / 3`), there exists `N₀` such that
     `x ^ n + y ^ n ≠ z ^ n` for all `n ≥ N₀` and all positive integers `x, y, z`.

3. **Conditional Murty–Wong Theorem & Erdős Problem 977 (`factorial` variant)**:
   - `Erdos977.murty_wong_chebyshev_of_abc`: assuming `ABC.abc` (using only Chebyshev's elementary
     primorial bound `primorial m ≤ 4 ^ m`), for every `κ < 1 / (2 * log 2)` one eventually has
     `κ * n * log n < P(n! + 1)`.
   - `Erdos977.erdos_977_factorial_of_abc`: resolves `Erdos977.erdos_977.variants.factorial`
     (`P(n! + 1) / n → ∞`) conditionally on `ABC.abc`.
   - `Erdos977.murty_wong_sharp_of_abc`: given `ABC.abc` and the upper Chebyshev `ϑ(m) ≤ (1+o(1))m`
     bound, yields Murty–Wong's full constant-1 inequality `P(n! + 1) > (1 - δ) * n * log n`.
-/

open Filter Topology

/-! ### Upstream definition of `Nat.maxPrimeFac` from `FormalConjecturesForMathlib` -/

namespace Nat

/-- The greatest prime divisor of a natural number `n > 1`.
Copied verbatim from `FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean`. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

lemma le_maxPrimeFac {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h_dvd : p ∣ n) :
    p ≤ maxPrimeFac n := by
  have hmem : p ∈ n.primeFactorsList := (mem_primeFactorsList hn).2 ⟨hp, h_dvd⟩
  have hlist : n.primeFactorsList ≠ [] := List.ne_nil_of_mem hmem
  have hn_one : n ≠ 1 := ((primeFactorsList_ne_nil n).1 hlist).ne'
  have hp_last : p ≤ n.primeFactorsList.getLast hlist :=
    (primeFactorsList_sorted n).pairwise.rel_getLast hmem
  simpa [maxPrimeFac, hn_one, List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hlist] using hp_last

end Nat

namespace ABC

/-! ### Upstream definitions from `FormalConjectures/Wikipedia/ABC.lean` -/

/-- The radical of `n` is the product of the distinct prime factors of `n`. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `log c / log (rad(abc))`. -/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/-- Global statement of `ABC.abc` across all `ε > 0`. -/
def ABCStmt : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite

/-- Global statement of `ABC.abc.variants.lt_constant_mul` across all `ε > 0`. -/
def ABCLtConstantMulStmt : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε)

/-- Global statement of `ABC.abc.variants.quality` across all `ε > 0`. -/
def ABCQualityStmt : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite

/-! ### Foundational properties of `radical` -/

@[simp]
theorem radical_one : radical 1 = 1 := by
  simp [radical]

theorem radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem two_le_radical {n : ℕ} (hn : 2 ≤ n) : 2 ≤ radical n := by
  have hp_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_mem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp_prime, Nat.minFac_dvd n, by omega⟩
  have hdvd : n.minFac ∣ radical n := Finset.dvd_prod_of_mem id hp_mem
  exact le_trans hp_prime.two_le (Nat.le_of_dvd (radical_pos n) hdvd)

theorem radical_dvd (n : ℕ) : radical n ∣ n := by
  unfold radical
  have hsub : ∀ s : Finset ℕ, s ⊆ n.primeFactors → s.prod id ∣ n := by
    intro s
    refine Finset.induction_on s (by simp) ?_
    intro p t hp_not_mem ih hsub
    have hp_mem : p ∈ n.primeFactors := hsub (Finset.mem_insert_self p t)
    have ht_sub : t ⊆ n.primeFactors :=
      Finset.Subset.trans (Finset.subset_insert p t) hsub
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have ht_dvd : t.prod id ∣ n := ih ht_sub
    have hcop : Nat.Coprime p (t.prod id) := by
      have hne_all : ∀ q ∈ t, Nat.Coprime p q := fun q hq => by
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (ht_sub hq)
        exact (Nat.coprime_primes hp_prime hq_prime).2 fun h => hp_not_mem (h ▸ hq)
      clear ht_dvd ht_sub ih hsub hp_not_mem
      induction t using Finset.induction_on with
      | empty => simp
      | insert q s hqs ihs =>
        rw [Finset.prod_insert hqs]
        exact (hne_all q (Finset.mem_insert_self q s)).mul_right
          (ihs fun r hr => hne_all r (Finset.mem_insert_of_mem hr))
    rw [Finset.prod_insert hp_not_mem]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd ht_dvd
  exact hsub n.primeFactors Finset.Subset.rfl

theorem radical_le {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
  Nat.le_of_dvd hn (radical_dvd n)

theorem radical_pow {n k : ℕ} (hk : k ≠ 0) : radical (n ^ k) = radical n := by
  simp [radical, Nat.primeFactors_pow n hk]

/-! ### Part 1: Equivalence of the three `ABC.lean` formulations -/

/-- For *every* real `ε` (not just `ε > 0`), the exceptional set in `ABC.abc` and the
quality-threshold set in `ABC.abc.variants.quality` are literally identical. -/
theorem exceptionalSet_eq_qualitySet (ε : ℝ) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c} =
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ quality a b c > (1 + ε)} := by
  ext ⟨a, b, c⟩
  change (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c) ↔
    (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ quality a b c > (1 + ε))
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun hc =>
    and_congr_right fun _ => and_congr_right fun habc => ?_
  have habc2 : 2 ≤ a * b * c := by
    have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
    have hc2 : 2 ≤ c := by omega
    nlinarith
  have hrad2 : 2 ≤ radical (a * b * c) := two_le_radical habc2
  set R : ℝ := (radical (a * b * c) : ℝ)
  have hR_two : (2 : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hrad2
  have hR_pos : 0 < R := by linarith
  have hR_gt_one : 1 < R := by linarith
  have hlogR_pos : 0 < R.log := Real.log_pos hR_gt_one
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  unfold quality
  rw [gt_iff_lt, lt_div_iff₀ hlogR_pos, ← Real.log_rpow hR_pos,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos hR_pos _) hc_pos]

/-- Pointwise equivalence between `ABC.abc` and `ABC.abc.variants.quality` at every `ε : ℝ`. -/
theorem abc_iff_quality_at (ε : ℝ) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite ↔
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ quality a b c > (1 + ε)}.Finite := by
  rw [exceptionalSet_eq_qualitySet]

/-- Pointwise implication at the same `ε` (whenever `-1 ≤ ε`, in particular for all `ε > 0`):
finiteness of exceptions implies existence of a uniform constant `K_ε`. -/
theorem abc_imp_lt_constant_mul_at (ε : ℝ) (hε : -1 ≤ ε)
    (hfin : {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite) :
    ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (radical <| a * b * c : ℝ)^(1 + ε) := by
  refine ⟨2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ), ?_⟩
  intro a b c ha hb hc hcop habc
  set R : ℝ := (radical (a * b * c) : ℝ)
  have habc2 : 2 ≤ a * b * c := by
    have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
    have hc2 : 2 ≤ c := by omega
    nlinarith
  have hR_two : (2 : ℝ) ≤ R := by dsimp [R]; exact_mod_cast two_le_radical habc2
  have hR_pos : 0 < R := by linarith
  have hR_one : (1 : ℝ) ≤ R := by linarith
  have hrpow_pos : 0 < R ^ (1 + ε) := Real.rpow_pos_of_pos hR_pos (1 + ε)
  have hrpow_ge_one : 1 ≤ R ^ (1 + ε) := Real.one_le_rpow hR_one (by linarith)
  have hsum_nonneg : 0 ≤ ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) :=
    Finset.sum_nonneg fun t _ => Nat.cast_nonneg t.2.2
  by_cases hlt : R ^ (1 + ε) < (c : ℝ)
  · have hmem : (a, b, c) ∈ hfin.toFinset :=
      hfin.mem_toFinset.2 ⟨ha, hb, hc, hcop, habc, hlt⟩
    have hc_le_sum : (c : ℝ) ≤ ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) :=
      Finset.single_le_sum (f := fun t : ℕ × ℕ × ℕ => (t.2.2 : ℝ))
        (fun t _ => Nat.cast_nonneg t.2.2) hmem
    have hK_pos : 0 < 2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) := by linarith
    calc
      (c : ℝ) < 2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) := by linarith
      _ = (2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ)) * R ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left hrpow_ge_one hK_pos.le
  · have hle : (c : ℝ) ≤ R ^ (1 + ε) := not_lt.1 hlt
    have h2 : (2 : ℝ) ≤ 2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ) := by linarith
    calc
      (c : ℝ) ≤ R ^ (1 + ε) := hle
      _ < 2 * R ^ (1 + ε) := by linarith
      _ ≤ (2 + ∑ t ∈ hfin.toFinset, (t.2.2 : ℝ)) * R ^ (1 + ε) :=
        mul_le_mul_of_nonneg_right h2 hrpow_pos.le

/-- Quantitative ε-halving implication: the uniform constant bound at `ε / 2` implies finiteness
of the exceptional set at `ε` (by bounding `rad(abc)` and hence `c` explicitly). -/
theorem lt_constant_mul_half_imp_abc (ε : ℝ) (hε : 0 < ε)
    (hK : ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (radical <| a * b * c : ℝ)^(1 + ε / 2)) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite := by
  obtain ⟨K, hK⟩ := hK
  set K' : ℝ := max K 1
  have hK'_one : 1 ≤ K' := le_max_right K 1
  have hK'_pos : 0 < K' := by linarith
  set B : ℕ := Nat.ceil (K' * (K' ^ (2 / ε)) ^ (1 + ε / 2))
  have hbox_fin : ((Set.Iic B) ×ˢ (Set.Iic B) ×ˢ (Set.Iic B)).Finite :=
    (Set.finite_Iic B).prod ((Set.finite_Iic B).prod (Set.finite_Iic B))
  refine hbox_fin.subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hcop, habc, hlt⟩
  set R : ℝ := (radical (a * b * c) : ℝ)
  have habc2 : 2 ≤ a * b * c := by
    have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
    have hc2 : 2 ≤ c := by omega
    nlinarith
  have hR_pos : 0 < R := by
    have h2 : (2 : ℝ) ≤ R := by dsimp [R]; exact_mod_cast two_le_radical habc2
    linarith
  have hltK : (c : ℝ) < K' * R ^ (1 + ε / 2) := by
    have h1 := hK a b c ha hb hc hcop habc
    have h2 : K * R ^ (1 + ε / 2) ≤ K' * R ^ (1 + ε / 2) :=
      mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_pos_of_pos hR_pos _).le
    linarith
  have hsplit : R ^ (1 + ε) = R ^ (ε / 2) * R ^ (1 + ε / 2) := by
    rw [← Real.rpow_add hR_pos]
    congr 1
    ring
  have hrpow_pos : 0 < R ^ (1 + ε / 2) := Real.rpow_pos_of_pos hR_pos _
  have hR_eps_lt : R ^ (ε / 2) < K' := by
    have hcomb : R ^ (ε / 2) * R ^ (1 + ε / 2) < K' * R ^ (1 + ε / 2) := by
      linarith [hlt, hltK, hsplit]
    exact lt_of_mul_lt_mul_right hcomb hrpow_pos.le
  have hR_le : R ≤ K' ^ (2 / ε) := by
    have hexp_pos : 0 < 2 / ε := div_pos zero_lt_two hε
    have h1 : (R ^ (ε / 2)) ^ (2 / ε) ≤ K' ^ (2 / ε) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hR_pos _).le hR_eps_lt.le hexp_pos.le
    rw [← Real.rpow_mul hR_pos.le] at h1
    have hmul : ε / 2 * (2 / ε) = 1 := by field_simp
    simpa [hmul] using h1
  have hc_le_real : (c : ℝ) ≤ K' * (K' ^ (2 / ε)) ^ (1 + ε / 2) := by
    have hpow_le : R ^ (1 + ε / 2) ≤ (K' ^ (2 / ε)) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow hR_pos.le hR_le (by linarith)
    have hmul_le : K' * R ^ (1 + ε / 2) ≤ K' * (K' ^ (2 / ε)) ^ (1 + ε / 2) :=
      mul_le_mul_of_nonneg_left hpow_le hK'_pos.le
    linarith
  have hc_le_B : c ≤ B := by
    have hceil : (c : ℝ) ≤ (B : ℝ) := le_trans hc_le_real (Nat.le_ceil _)
    exact Nat.cast_le.1 hceil
  have ha_le_B : a ≤ B := le_trans (by omega : a ≤ c) hc_le_B
  have hb_le_B : b ≤ B := le_trans (by omega : b ≤ c) hc_le_B
  exact ⟨ha_le_B, hb_le_B, hc_le_B⟩

/-- Full equivalence of `ABC.abc` and `ABC.abc.variants.lt_constant_mul`. -/
theorem abc_iff_lt_constant_mul : ABCStmt ↔ ABCLtConstantMulStmt := by
  constructor
  · intro habc ε hε
    exact abc_imp_lt_constant_mul_at ε (by linarith) (habc ε hε)
  · intro hlt ε hε
    exact lt_constant_mul_half_imp_abc ε hε (hlt (ε / 2) (by linarith))

/-- Full equivalence of `ABC.abc` and `ABC.abc.variants.quality`. -/
theorem abc_iff_quality : ABCStmt ↔ ABCQualityStmt :=
  forall₂_congr fun ε _ => abc_iff_quality_at ε

/-- Full equivalence of `ABC.abc.variants.lt_constant_mul` and `ABC.abc.variants.quality`. -/
theorem lt_constant_mul_iff_quality : ABCLtConstantMulStmt ↔ ABCQualityStmt :=
  abc_iff_lt_constant_mul.symm.trans abc_iff_quality

/-! ### Part 2: Conditional Asymptotic Fermat's Last Theorem -/

private lemma pairwise_coprime_of_add {a b c : ℕ} (hcop : Nat.Coprime a b) (habc : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := by
    rw [← habc]
    exact Nat.coprime_self_add_right.2 hcop
  have hbc : Nat.Coprime b c := by
    rw [← habc]
    exact Nat.coprime_add_self_right.2 hcop.symm
  intro u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (huv rfl).elim
  · exact hcop
  · exact hac
  · exact hcop.symm
  · exact (huv rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (huv rfl).elim

/-- Assuming `ABC.abc` solely at the single parameter `ε = 1 / 3`, Fermat's Last Theorem holds
for all sufficiently large exponents `n`. -/
theorem asymptotic_flt_of_abc_one_third
    (h13 : {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + (1 / 3 : ℝ)) < c}.Finite) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x ^ n + y ^ n ≠ z ^ n := by
  set M : ℕ := 1 + ∑ t ∈ h13.toFinset, t.2.2
  refine ⟨max 4 M, ?_⟩
  intro n hn x y z hx hy hz heq
  have hn4 : 4 ≤ n := le_trans (le_max_left 4 M) hn
  have hnM : M ≤ n := le_trans (le_max_right 4 M) hn
  have hn0 : n ≠ 0 := by omega
  -- Reduce `(x, y, z)` to a pairwise coprime solution `(x', y', z')` via `g = gcd x y`.
  set g : ℕ := Nat.gcd x y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  set x' : ℕ := x / g
  set y' : ℕ := y / g
  have hx_eq : x' * g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hy_eq : y' * g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have hcop_xy' : Nat.Coprime x' y' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hgn_dvd_zn : g ^ n ∣ z ^ n := by
    rw [← heq, ← hx_eq, ← hy_eq, mul_pow, mul_pow]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
  have hg_dvd_z : g ∣ z := (Nat.pow_dvd_pow_iff hn0).1 hgn_dvd_zn
  set z' : ℕ := z / g
  have hz_eq : z' * g = z := Nat.div_mul_cancel hg_dvd_z
  have hx'_pos : 0 < x' := Nat.pos_of_ne_zero fun h0 => by
    have hx0 : x = 0 := by rw [← hx_eq, h0, zero_mul]
    exact hx.ne' hx0
  have hy'_pos : 0 < y' := Nat.pos_of_ne_zero fun h0 => by
    have hy0 : y = 0 := by rw [← hy_eq, h0, zero_mul]
    exact hy.ne' hy0
  have hz'_pos : 0 < z' := Nat.pos_of_ne_zero fun h0 => by
    have hz0 : z = 0 := by rw [← hz_eq, h0, zero_mul]
    exact hz.ne' hz0
  have heq' : x' ^ n + y' ^ n = z' ^ n := by
    have hgn_pos : 0 < g ^ n := pow_pos hg_pos n
    have hmul : (x' ^ n + y' ^ n) * g ^ n = z' ^ n * g ^ n := by
      calc
        (x' ^ n + y' ^ n) * g ^ n = (x' * g) ^ n + (y' * g) ^ n := by ring
        _ = (z' * g) ^ n := by rw [hx_eq, hy_eq, hz_eq, heq]
        _ = z' ^ n * g ^ n := by ring
    exact Nat.eq_of_mul_eq_mul_right hgn_pos hmul
  -- Show `z' ≥ 2` and `x', y' < z'`.
  have hzn_ge_two : 2 ≤ z' ^ n := by
    have hx1 : 1 ≤ x' ^ n := Nat.one_le_pow n x' hx'_pos
    have hy1 : 1 ≤ y' ^ n := Nat.one_le_pow n y' hy'_pos
    omega
  have hz'_ge_two : 2 ≤ z' := by
    by_contra! hlt2
    have hz1 : z' = 1 := by omega
    rw [hz1, one_pow] at hzn_ge_two
    omega
  have hx'_lt : x' < z' := by
    by_contra! hge
    have hle : z' ^ n ≤ x' ^ n := Nat.pow_le_pow_left hge n
    have hy1 : 1 ≤ y' ^ n := Nat.one_le_pow n y' hy'_pos
    omega
  have hy'_lt : y' < z' := by
    by_contra! hge
    have hle : z' ^ n ≤ y' ^ n := Nat.pow_le_pow_left hge n
    have hx1 : 1 ≤ x' ^ n := Nat.one_le_pow n x' hx'_pos
    omega
  -- Show `(x'^n, y'^n, z'^n)` belongs to the exceptional set at `ε = 1/3`.
  have hcop_pow : ({x' ^ n, y' ^ n, z' ^ n} : Set ℕ).Pairwise Nat.Coprime :=
    pairwise_coprime_of_add (hcop_xy'.pow n n) heq'
  have hrad_lt_z3 : radical (x' ^ n * y' ^ n * z' ^ n) < z' ^ 3 := by
    have hpow_eq : x' ^ n * y' ^ n * z' ^ n = (x' * y' * z') ^ n := by ring
    rw [hpow_eq, radical_pow hn0]
    have hxyz_pos : 0 < x' * y' * z' := Nat.mul_pos (Nat.mul_pos hx'_pos hy'_pos) hz'_pos
    have hrad_le : radical (x' * y' * z') ≤ x' * y' * z' := radical_le hxyz_pos
    have hxy_lt : x' * y' < z' * z' := Nat.mul_lt_mul'' hx'_lt hy'_lt
    have hxyz_lt : x' * y' * z' < z' ^ 3 := by
      calc
        x' * y' * z' < (z' * z') * z' := Nat.mul_lt_mul_of_pos_right hxy_lt hz'_pos
        _ = z' ^ 3 := by ring
    exact lt_of_le_of_lt hrad_le hxyz_lt
  have hrpow_lt :
      (radical (x' ^ n * y' ^ n * z' ^ n) : ℝ) ^ (1 + (1 / 3 : ℝ)) < ((z' ^ n : ℕ) : ℝ) := by
    have hR_nonneg : (0 : ℝ) ≤ (radical (x' ^ n * y' ^ n * z' ^ n) : ℝ) := Nat.cast_nonneg _
    have hlt_real : (radical (x' ^ n * y' ^ n * z' ^ n) : ℝ) < (z' : ℝ) ^ (3 : ℕ) := by
      exact_mod_cast hrad_lt_z3
    have hz'_pos_real : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast hz'_pos
    have hstep1 :
        (radical (x' ^ n * y' ^ n * z' ^ n) : ℝ) ^ (1 + (1 / 3 : ℝ)) <
          ((z' : ℝ) ^ (3 : ℕ)) ^ (1 + (1 / 3 : ℝ)) :=
      Real.rpow_lt_rpow hR_nonneg hlt_real (by norm_num)
    have hstep2 : ((z' : ℝ) ^ (3 : ℕ)) ^ (1 + (1 / 3 : ℝ)) = (z' : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast (z' : ℝ) 3, ← Real.rpow_mul hz'_pos_real.le]
      norm_num
    have hstep3 : (z' : ℝ) ^ (4 : ℕ) ≤ ((z' ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right hz'_pos hn4
    linarith
  have hmem : (x' ^ n, y' ^ n, z' ^ n) ∈ h13.toFinset :=
    h13.mem_toFinset.2 ⟨pow_pos hx'_pos n, pow_pos hy'_pos n, pow_pos hz'_pos n,
      hcop_pow, heq', hrpow_lt⟩
  have hzn_lt_M : z' ^ n < M := by
    have hle : z' ^ n ≤ ∑ t ∈ h13.toFinset, t.2.2 :=
      Finset.single_le_sum (f := fun t : ℕ × ℕ × ℕ => t.2.2) (fun _ _ => Nat.zero_le _) hmem
    dsimp [M]
    omega
  have h2n_le_zn : 2 ^ n ≤ z' ^ n := Nat.pow_le_pow_left hz'_ge_two n
  have hn_lt_2n : n < 2 ^ n := Nat.lt_two_pow_self
  omega

/-- Conditional Asymptotic Fermat's Last Theorem from `ABCStmt`. -/
theorem asymptotic_flt_of_abc (habc : ABCStmt) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x ^ n + y ^ n ≠ z ^ n :=
  asymptotic_flt_of_abc_one_third (habc (1 / 3) (by norm_num))

end ABC

/-! ### Part 3: Conditional Murty–Wong Bound & Erdős Problem 977 (`factorial` variant) -/

namespace Erdos977

open ABC

/-- Elementary lower bound on `n!`: for any `k, n`, `(k + 1) ^ (n - k) ≤ n!`. -/
private lemma pow_sub_le_factorial (k n : ℕ) :
    (k + 1) ^ (n - k) ≤ n.factorial := by
  rw [← Finset.prod_range_add_one_eq_factorial]
  have hsub : Finset.Ico k n ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
  have h1 : ∏ _i ∈ Finset.Ico k n, (k + 1) ≤ ∏ i ∈ Finset.Ico k n, (i + 1) := by
    refine Finset.prod_le_prod fun i hi => ?_
    have hik : k ≤ i := (Finset.mem_Ico.1 hi).1
    omega
  have h2 : ∏ i ∈ Finset.Ico k n, (i + 1) ≤ ∏ i ∈ Finset.range n, (i + 1) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun i _ _ => by omega
  simpa [Finset.prod_const, Nat.card_Ico] using le_trans h1 h2

/-- Asymptotic lower bound on `log (n!)`: for every `η ∈ (0, 1)`, eventually
`(1 - η) * n * log n ≤ log (n!)`. Proved directly without external Stirling imports. -/
theorem eventually_log_factorial_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ n : ℕ in atTop, (1 - η) * (n : ℝ) * Real.log n ≤ Real.log (n.factorial : ℝ) := by
  set δ : ℝ := η / 2
  have hδ_def : δ = η / 2 := rfl
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ n : ℕ in atTop, (-(1 - δ) * Real.log δ) / δ ≤ Real.log (n : ℝ) :=
    hlog_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev_log, eventually_ge_atTop (Nat.ceil (1 / δ) + 2)] with n hn_log hn_big
  set k : ℕ := Nat.floor (δ * (n : ℝ))
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := by omega
    exact_mod_cast (by omega : 0 < n)
  have hk_le_real : (k : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
  have hδn_lt_n : δ * (n : ℝ) < (n : ℝ) := by nlinarith
  have hk_le_n : k ≤ n := by
    have : (k : ℝ) < (n : ℝ) := lt_of_le_of_lt hk_le_real hδn_lt_n
    exact_mod_cast this.le
  have hk1_gt : δ * (n : ℝ) < (k + 1 : ℕ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (δ * (n : ℝ))
  have hpow_le : (((k + 1 : ℕ) : ℝ) ^ (n - k : ℕ)) ≤ (n.factorial : ℝ) := by
    exact_mod_cast pow_sub_le_factorial k n
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog_pow :
      ((n - k : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    have h1 := Real.log_le_log (pow_pos hk1_pos (n - k)) hpow_le
    simpa [Real.log_pow] using h1
  have hδn_ge_one : 1 ≤ δ * (n : ℝ) := by
    have hceil_nat : Nat.ceil (1 / δ) ≤ n := by omega
    have hceil : 1 / δ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil (1 / δ)) (by exact_mod_cast hceil_nat)
    have hmul := (div_le_iff₀ hδ0).1 hceil
    linarith
  have hlog_k1_ge : Real.log δ + Real.log (n : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [← Real.log_mul hδ0.ne' hn_pos_real.ne']
    exact Real.log_le_log (by positivity) hk1_gt.le
  have hlog_k1_nonneg : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by linarith)
  have hsub_ge : (1 - δ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_le_n]
    linarith
  have hstep1 :
      (1 - δ) * (n : ℝ) * (Real.log δ + Real.log (n : ℝ)) ≤ Real.log (n.factorial : ℝ) := by
    calc
      (1 - δ) * (n : ℝ) * (Real.log δ + Real.log (n : ℝ))
          ≤ (1 - δ) * (n : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_k1_ge (by positivity)
      _ ≤ ((n - k : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hsub_ge hlog_k1_nonneg
      _ ≤ Real.log (n.factorial : ℝ) := hlog_pow
  have hδ_ineq : -(1 - δ) * Real.log δ ≤ δ * Real.log (n : ℝ) := by
    have htmp := (div_le_iff₀ hδ0).1 hn_log
    linarith
  have hstep2 :
      (1 - η) * (n : ℝ) * Real.log (n : ℝ) ≤
        (1 - δ) * (n : ℝ) * (Real.log δ + Real.log (n : ℝ)) := by
    have hdiff :
        (1 - δ) * (n : ℝ) * (Real.log δ + Real.log (n : ℝ)) -
          (1 - η) * (n : ℝ) * Real.log (n : ℝ) =
        (n : ℝ) * (δ * Real.log (n : ℝ) + (1 - δ) * Real.log δ) := by
      rw [hδ_def]
      ring
    have hinner : 0 ≤ δ * Real.log (n : ℝ) + (1 - δ) * Real.log δ := by linarith
    nlinarith [mul_nonneg hn_pos_real.le hinner]
  exact le_trans hstep2 hstep1

/-- Every prime factor of `1 * n! * (n! + 1)` is at most `P(n! + 1)`, so
`rad(1 * n! * (n! + 1)) ≤ primorial (P(n! + 1))`. -/
theorem radical_factorial_succ_le_primorial (n : ℕ) :
    radical (1 * n.factorial * (n.factorial + 1)) ≤
      primorial (Nat.maxPrimeFac (n.factorial + 1)) := by
  set P : ℕ := Nat.maxPrimeFac (n.factorial + 1)
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  set q : ℕ := (n.factorial + 1).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ n.factorial + 1 := Nat.minFac_dvd _
  have hn_lt_q : n < q := by
    by_contra! hle
    have hq_dvd_fac : q ∣ n.factorial := Nat.dvd_factorial hq_prime.pos hle
    have hq_dvd_one : q ∣ 1 := (Nat.dvd_add_right hq_dvd_fac).1 hq_dvd
    exact hq_prime.not_dvd_one hq_dvd_one
  have hq_le_P : q ≤ P := Nat.le_maxPrimeFac (by omega) hq_prime hq_dvd
  have hn_lt_P : n < P := lt_of_lt_of_le hn_lt_q hq_le_P
  unfold radical primorial
  refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun p hp _ =>
    (Nat.Prime.one_lt (Finset.mem_filter.1 hp).2).le
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n.factorial * (n.factorial + 1) := by
    simpa [one_mul] using Nat.dvd_of_mem_primeFactors hp
  have hp_le_P : p ≤ P := by
    rcases hp_prime.dvd_mul.1 hp_dvd with hdvd_fac | hdvd_succ
    · have hp_le_n : p ≤ n := (hp_prime.dvd_factorial).1 hdvd_fac
      omega
    · exact Nat.le_maxPrimeFac (by omega) hp_prime hdvd_succ
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp_prime⟩

/-- Conditional Chebyshev–Murty–Wong bound (zero PNT required): assuming `ABCStmt`, for every
`κ < 1 / (2 * log 2)`, eventually `κ * n * log n < P(n! + 1)`. -/
theorem murty_wong_chebyshev_of_abc (habc : ABCStmt) {κ : ℝ}
    (hκ : κ < 1 / (2 * Real.log 2)) :
    ∀ᶠ n : ℕ in atTop,
      κ * (n : ℝ) * Real.log n < (Nat.maxPrimeFac (n.factorial + 1) : ℝ) := by
  have hlt_const := ABC.abc_iff_lt_constant_mul.1 habc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2log2_pos : 0 < 2 * Real.log 2 := by positivity
  by_cases hκ_pos : 0 < κ
  · set gap : ℝ := 1 - κ * (2 * Real.log 2)
    have hgap_def : gap = 1 - κ * (2 * Real.log 2) := rfl
    have hgap_pos : 0 < gap := by
      have : κ * (2 * Real.log 2) < 1 := (lt_div_iff₀ h2log2_pos).1 hκ
      linarith
    have hgap_lt_one : gap < 1 := by
      rw [hgap_def]
      nlinarith
    set ε : ℝ := gap / (2 * (κ * (2 * Real.log 2)))
    have hε_pos : 0 < ε := by positivity
    have hprod_lt_one : κ * (1 + ε) * (2 * Real.log 2) = 1 - gap / 2 := by
      dsimp [ε, gap]
      field_simp
      ring
    set η : ℝ := gap / 4
    have hη_def : η = gap / 4 := rfl
    have hη0 : 0 < η := by linarith
    have hη1 : η < 1 := by linarith
    obtain ⟨K, hK⟩ := hlt_const ε hε_pos
    set K' : ℝ := max K 1
    have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    have hlog_atTop : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hev_K : ∀ᶠ n : ℕ in atTop, Real.log K' / (gap / 4) < (n : ℝ) * Real.log (n : ℝ) :=
      hlog_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [eventually_ge_atTop 2, eventually_log_factorial_ge hη0 hη1, hev_K] with
      n hn2 hn_fac hn_K
    set P : ℕ := Nat.maxPrimeFac (n.factorial + 1)
    have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
    have hcop : ({1, n.factorial, n.factorial + 1} : Set ℕ).Pairwise Nat.Coprime := by
      have h1 : Nat.Coprime 1 n.factorial := Nat.coprime_one_left _
      have h2 : Nat.Coprime 1 (n.factorial + 1) := Nat.coprime_one_left _
      have h3 : Nat.Coprime n.factorial (n.factorial + 1) := by simp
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
    have habc_ineq :
        ((n.factorial + 1 : ℕ) : ℝ) <
          K' * (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + ε) := by
      have h1 := hK 1 n.factorial (n.factorial + 1) zero_lt_one hfac_pos (by omega) hcop
        (add_comm 1 n.factorial)
      have hR_pos : 0 < (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) := by
        exact_mod_cast radical_pos _
      have h2 :
          K * (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + ε) ≤
            K' * (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_pos_of_pos hR_pos _).le
      linarith
    have hrad_le_4P :
        radical (1 * n.factorial * (n.factorial + 1)) ≤ 4 ^ P :=
      le_trans (radical_factorial_succ_le_primorial n) (primorial_le_four_pow P)
    have hfac_lt_4P :
        (n.factorial : ℝ) < K' * ((4 : ℝ) ^ P) ^ (1 + ε) := by
      have hrad_real :
          (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ≤ (4 : ℝ) ^ P := by
        exact_mod_cast hrad_le_4P
      have hpow_le :
          (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + ε) ≤
            ((4 : ℝ) ^ P) ^ (1 + ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_real (by positivity)
      have hmul_le :
          K' * (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + ε) ≤
            K' * ((4 : ℝ) ^ P) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left hpow_le hK'_pos.le
      have hn_lt_succ : (n.factorial : ℝ) < ((n.factorial + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self n.factorial
      linarith
    have hlog_lt :
        Real.log (n.factorial : ℝ) <
          Real.log K' + (1 + ε) * (2 * Real.log 2) * (P : ℝ) := by
      have h4P_pos : (0 : ℝ) < (4 : ℝ) ^ P := by positivity
      have hfac_real_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast hfac_pos
      have hlog := Real.log_lt_log hfac_real_pos hfac_lt_4P
      rw [Real.log_mul hK'_pos.ne' (Real.rpow_pos_of_pos h4P_pos _).ne',
        Real.log_rpow h4P_pos, Real.log_pow] at hlog
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      rw [hlog4] at hlog
      linarith
    have hgap4_pos : 0 < gap / 4 := by linarith
    have hlogK_lt : Real.log K' < (gap / 4) * ((n : ℝ) * Real.log (n : ℝ)) := by
      have htmp := (div_lt_iff₀ hgap4_pos).1 hn_K
      linarith
    have hmain :
        (1 - gap / 2) * ((n : ℝ) * Real.log (n : ℝ)) <
          (1 + ε) * (2 * Real.log 2) * (P : ℝ) := by
      rw [hη_def] at hn_fac
      linarith
    have hcoeff_eq :
        (1 - gap / 2) * ((n : ℝ) * Real.log (n : ℝ)) =
          (1 + ε) * (2 * Real.log 2) * (κ * (n : ℝ) * Real.log (n : ℝ)) := by
      rw [← hprod_lt_one]
      ring
    rw [hcoeff_eq] at hmain
    have hfactor_pos : 0 < (1 + ε) * (2 * Real.log 2) := by positivity
    exact lt_of_mul_lt_mul_left hmain hfactor_pos.le
  · have hκ_le : κ ≤ 0 := not_lt.1 hκ_pos
    filter_upwards [eventually_ge_atTop 2] with n hn2
    set q : ℕ := (n.factorial + 1).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by have := Nat.factorial_pos n; omega)
    have hq_le_P : q ≤ Nat.maxPrimeFac (n.factorial + 1) :=
      Nat.le_maxPrimeFac (by have := Nat.factorial_pos n; omega) hq_prime (Nat.minFac_dvd _)
    have hP_pos : (0 : ℝ) < (Nat.maxPrimeFac (n.factorial + 1) : ℝ) := by
      have : 0 < Nat.maxPrimeFac (n.factorial + 1) := lt_of_lt_of_le hq_prime.pos hq_le_P
      exact_mod_cast this
    have hn_nonneg : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    have hκ_nonpos : κ * (n : ℝ) * Real.log (n : ℝ) ≤ 0 := by
      have : κ * ((n : ℝ) * Real.log (n : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hκ_le hn_nonneg
      linarith
    linarith

/-- Conditional resolution of `Erdos977.erdos_977.variants.factorial` from `ABCStmt`:
`P(n! + 1) / n → ∞` as `n → ∞`. -/
theorem erdos_977_factorial_of_abc (habc : ABCStmt) :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set κ : ℝ := 1 / (4 * Real.log 2)
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt : κ < 1 / (2 * Real.log 2) := by
    dsimp [κ]
    exact div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have hev := murty_wong_chebyshev_of_abc habc hκ_lt
  have htend : Tendsto (fun n : ℕ => κ * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hκ_pos
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ htend
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [le_div_iff₀ hn_pos]
  linarith

/-- Full sharp constant-1 Murty–Wong theorem (2002): assuming `ABCStmt` and the upper Chebyshev
bound `log (primorial m) ≤ (1 + o(1)) m`, for every `δ > 0` eventually
`(1 - δ) * n * log n < P(n! + 1)`. -/
theorem murty_wong_sharp_of_abc (habc : ABCStmt)
    (htheta : ∀ θ : ℝ, 0 < θ →
      ∀ᶠ m : ℕ in atTop, Real.log (primorial m : ℝ) ≤ (1 + θ) * (m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (1 - δ) * (n : ℝ) * Real.log n < (Nat.maxPrimeFac (n.factorial + 1) : ℝ) := by
  by_cases hδ1 : 1 ≤ δ
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hev := murty_wong_chebyshev_of_abc (κ := 0) habc (by positivity)
    filter_upwards [hev, eventually_ge_atTop 2] with n hn0 hn2
    have hn_nonneg : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    have hle0 : (1 - δ) * (n : ℝ) * Real.log (n : ℝ) ≤ 0 := by nlinarith
    linarith
  · have hδ_lt_one : δ < 1 := not_le.1 hδ1
    have hlt_const := ABC.abc_iff_lt_constant_mul.1 habc
    set ε : ℝ := δ / 4
    have hε_def : ε = δ / 4 := rfl
    have hε_pos : 0 < ε := by linarith
    have hprod_lt : (1 - δ) * (1 + ε) ^ 2 < 1 - δ / 4 := by
      rw [hε_def]
      nlinarith [sq_nonneg δ]
    obtain ⟨K, hK⟩ := hlt_const ε hε_pos
    set K' : ℝ := max K 1
    have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    have hP_atTop : Tendsto (fun n : ℕ => Nat.maxPrimeFac (n.factorial + 1)) atTop atTop := by
      rw [tendsto_atTop]
      intro B
      have hdiv := (tendsto_atTop.1 (erdos_977_factorial_of_abc habc)) (B : ℝ)
      filter_upwards [hdiv, eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have h1 : (B : ℝ) * (n : ℝ) ≤ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) :=
        (le_div_iff₀ hn_pos).1 hn
      have h2 : (B : ℝ) ≤ (B : ℝ) * (n : ℝ) := by
        have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
        nlinarith
      exact_mod_cast le_trans h2 h1
    have hev_theta :
        ∀ᶠ n : ℕ in atTop,
          Real.log (primorial (Nat.maxPrimeFac (n.factorial + 1)) : ℝ) ≤
            (1 + ε) * (Nat.maxPrimeFac (n.factorial + 1) : ℝ) :=
      hP_atTop.eventually (htheta ε hε_pos)
    have hlog_atTop : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hev_K : ∀ᶠ n : ℕ in atTop, Real.log K' / (δ / 8) < (n : ℝ) * Real.log (n : ℝ) :=
      hlog_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [eventually_ge_atTop 2,
      eventually_log_factorial_ge (η := δ / 8) (by linarith) (by linarith),
      hev_theta, hev_K] with n hn2 hn_fac hn_theta hn_K
    set P : ℕ := Nat.maxPrimeFac (n.factorial + 1)
    have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
    have hcop : ({1, n.factorial, n.factorial + 1} : Set ℕ).Pairwise Nat.Coprime := by
      have h1 : Nat.Coprime 1 n.factorial := Nat.coprime_one_left _
      have h2 : Nat.Coprime 1 (n.factorial + 1) := Nat.coprime_one_left _
      have h3 : Nat.Coprime n.factorial (n.factorial + 1) := by simp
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
    have habc_ineq :
        (n.factorial : ℝ) <
          K' * (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + ε) := by
      have h1 := hK 1 n.factorial (n.factorial + 1) zero_lt_one hfac_pos (by omega) hcop
        (add_comm 1 n.factorial)
      have hR_pos : 0 < (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) := by
        exact_mod_cast radical_pos _
      have h2 :
          K * (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + ε) ≤
            K' * (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_pos_of_pos hR_pos _).le
      have hn_lt : (n.factorial : ℝ) < ((n.factorial + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self n.factorial
      linarith
    have hprim_pos : (0 : ℝ) < (primorial P : ℝ) := by exact_mod_cast primorial_pos P
    have hrad_le_prim :
        (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ≤ (primorial P : ℝ) := by
      exact_mod_cast radical_factorial_succ_le_primorial n
    have hfac_lt_prim : (n.factorial : ℝ) < K' * (primorial P : ℝ) ^ (1 + ε) := by
      have hpow :
          (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + ε) ≤
            (primorial P : ℝ) ^ (1 + ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_prim (by positivity)
      linarith [mul_le_mul_of_nonneg_left hpow hK'_pos.le]
    have hlog_lt :
        Real.log (n.factorial : ℝ) < Real.log K' + (1 + ε) ^ 2 * (P : ℝ) := by
      have hlog := Real.log_lt_log (by exact_mod_cast hfac_pos) hfac_lt_prim
      rw [Real.log_mul hK'_pos.ne' (Real.rpow_pos_of_pos hprim_pos _).ne',
        Real.log_rpow hprim_pos] at hlog
      have hmul_theta :
          (1 + ε) * Real.log (primorial P : ℝ) ≤ (1 + ε) * ((1 + ε) * (P : ℝ)) :=
        mul_le_mul_of_nonneg_left hn_theta (by positivity)
      nlinarith
    have hδ8_pos : 0 < δ / 8 := by linarith
    have hlogK_lt : Real.log K' < (δ / 8) * ((n : ℝ) * Real.log (n : ℝ)) := by
      have htmp := (div_lt_iff₀ hδ8_pos).1 hn_K
      linarith
    have h1 : (1 - δ / 4) * ((n : ℝ) * Real.log (n : ℝ)) < (1 + ε) ^ 2 * (P : ℝ) := by
      linarith
    have h2 :
        (1 + ε) ^ 2 * ((1 - δ) * (n : ℝ) * Real.log (n : ℝ)) ≤
          (1 - δ / 4) * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hnlog_nonneg : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
        mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      nlinarith
    have hfactor_pos : 0 < (1 + ε) ^ 2 := by positivity
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h2 h1) hfactor_pos.le

end Erdos977

#print axioms ABC.exceptionalSet_eq_qualitySet
#print axioms ABC.abc_iff_lt_constant_mul
#print axioms ABC.abc_iff_quality
#print axioms ABC.lt_constant_mul_iff_quality
#print axioms ABC.asymptotic_flt_of_abc_one_third
#print axioms ABC.asymptotic_flt_of_abc
#print axioms Erdos977.murty_wong_chebyshev_of_abc
#print axioms Erdos977.erdos_977_factorial_of_abc
#print axioms Erdos977.murty_wong_sharp_of_abc
