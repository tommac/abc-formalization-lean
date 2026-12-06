import EquivalencesAndConsequences

/-!
# Verified Radical-Pigeonhole Engine for High-Quality *abc*-Hit Enumeration

This module proves the soundness and completeness of an unboxed, structural-recursion
branch-and-bound verifier for enumerating **all** coprime positive triples `a + b = c ≤ C_max`
(`a ≤ b`) whose quality `q(a, b, c) = log c / log rad(abc)` exceeds a rational threshold
`p_exp / q_exp` (with `0 < q_exp ≤ p_exp`).

## Mathematical Overview

1. **Exact Rational Quality Bridge (`quality_gt_div_iff`):**
   For coprime positive `a + b = c`, `quality a b c > p_exp / q_exp` holds if and only if the
   pure natural-number inequality `(radical (a * b * c)) ^ p_exp < c ^ q_exp` holds.
2. **Radical-Pigeonhole Reduction (`pigeonhole_pair`):**
   Setting `R_x = radical x`, coprimality gives `radical (a * b * c) = R_a * R_b * R_c`, hence
   `(R_a * R_b) * (R_a * R_c) * (R_b * R_c) = radical(abc) ^ 2`.
   Consequently, at least one pair `(u, v)` among `(a, b)`, `(a, c)`, `(b, c)` satisfies
   `(R_u * R_v) ^ 3 ≤ radical(abc) ^ 2`, which forces:
   - `0 < u < v ≤ C_max` and `Nat.Coprime R_u R_v`,
   - `R_u * R_v ≤ B` whenever `C_max ^ (2 * q_exp) ≤ (B + 1) ^ (3 * p_exp)`, and
   - `(R_u * R_v) ^ (3 * p_exp) < (2 * v) ^ (2 * q_exp)` (since `c < 2 * v` in all three cases).
3. **Pure Kernel-Primitive Unboxed Verifier (`runVerifyShards_complete`):**
   - Uses `cond`, `Nat.ble`, and `Nat.beq` directly (avoiding `@ite` / `Decidable` proof-term
     allocation during `decide +kernel` reduction).
   - Supports arbitrary `K`-way bucket sharding (`filterIdxMod`) so large searches compile in
     parallel across `lake build` worker threads.
-/

namespace ABC.Quality

/-! ### Part 1: Multiplicativity of `ABC.radical` and the Rational Quality Bridge -/

theorem radical_prime {p : ℕ} (hp : p.Prime) : radical p = p := by
  simp [radical, hp.primeFactors]

theorem radical_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0) :
    radical (m * n) = radical m * radical n := by
  have hdisj : Disjoint m.primeFactors n.primeFactors := by
    refine Finset.disjoint_left.2 fun p hpm hpn => ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvd : p ∣ Nat.gcd m n :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hpn)
    rw [h] at hdvd
    exact hp.not_dvd_one hdvd
  unfold radical
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hdisj]

theorem radical_triple_of_coprime {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (habc : a + b = c) :
    radical (a * b * c) = radical a * radical b * radical c := by
  have hc : 0 < c := by omega
  have hac : Nat.Coprime a c := by
    rw [← habc]
    exact Nat.coprime_self_add_right.2 hab
  have hbc : Nat.Coprime b c := by
    have hba : b + a = c := by omega
    rw [← hba]
    exact Nat.coprime_self_add_right.2 hab.symm
  have hab_c : Nat.Coprime (a * b) c := hac.mul_left hbc
  rw [radical_mul_of_coprime hab_c (Nat.mul_pos ha hb).ne' hc.ne',
    radical_mul_of_coprime hab ha.ne' hb.ne']

/-- For `0 < a, 0 < b, a + b = c`, pairwise coprimality of `{a, b, c}` is equivalent to
`Nat.Coprime a b`. -/
theorem pairwise_coprime_iff_coprime {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ Nat.Coprime a b := by
  constructor
  · intro hpw
    by_cases hne : a = b
    · subst hne
      have hac : Nat.Coprime a c := hpw (by simp) (by simp) (by omega)
      have hdvd : a ∣ Nat.gcd a c := Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
      rw [hac] at hdvd
      have ha1 : a = 1 := Nat.eq_one_of_dvd_one hdvd
      subst ha1
      decide
    · exact hpw (by simp) (by simp) hne
  · intro hab
    have hac : Nat.Coprime a c := by rw [← habc]; exact Nat.coprime_self_add_right.2 hab
    have hbc : Nat.Coprime b c := by
      have hba : b + a = c := by omega
      rw [← hba]; exact Nat.coprime_self_add_right.2 hab.symm
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim

/-- Exact equivalence between rational quality threshold `quality a b c > p_exp / q_exp` and the
integer power inequality `(radical (a * b * c)) ^ p_exp < c ^ q_exp`. -/
theorem quality_gt_div_iff {a b c p_exp q_exp : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hq : 0 < q_exp) :
    quality a b c > (p_exp : ℝ) / (q_exp : ℝ) ↔
      (radical (a * b * c)) ^ p_exp < c ^ q_exp := by
  have hc : 2 ≤ c := by omega
  have habc2 : 2 ≤ a * b * c := by
    have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
    nlinarith
  have hrad2 : 2 ≤ radical (a * b * c) := two_le_radical habc2
  set R : ℕ := radical (a * b * c)
  have hR_real_two : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hR_gt_one : (1 : ℝ) < (R : ℝ) := by linarith
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos hR_gt_one
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hq_pos : (0 : ℝ) < (q_exp : ℝ) := by exact_mod_cast hq
  unfold quality
  rw [gt_iff_lt, div_lt_div_iff₀ hq_pos hlogR_pos, ← Real.log_pow, mul_comm (Real.log (c : ℝ)),
    ← Real.log_pow, Real.log_lt_log_iff (pow_pos hR_pos p_exp) (pow_pos hc_pos q_exp)]
  exact_mod_cast Iff.rfl

/-! ### Part 2: Radical-Pigeonhole Reduction -/

private lemma mul_lt_mul_nat {x1 y1 x2 y2 : ℕ} (h1 : x1 < y1) (h2 : x2 < y2) :
    x1 * x2 < y1 * y2 :=
  calc
    x1 * x2 ≤ x1 * y2 := Nat.mul_le_mul_left x1 h2.le
    _ < y1 * y2 := Nat.mul_lt_mul_of_pos_right h1 (by omega)

private lemma rad_pair_bounds {u v c B C_max p_exp q_exp R : ℕ}
    (huv : (radical u * radical v) ^ 3 ≤ R ^ 2)
    (hR : R ^ p_exp < c ^ q_exp)
    (hc_max : c ≤ C_max)
    (hc_2v : c < 2 * v)
    (hq : 0 < q_exp)
    (hB : C_max ^ (2 * q_exp) ≤ (B + 1) ^ (3 * p_exp)) :
    radical u * radical v ≤ B ∧
      (radical u * radical v) ^ (3 * p_exp) < (2 * v) ^ (2 * q_exp) := by
  have h1 : (radical u * radical v) ^ (3 * p_exp) ≤ R ^ (2 * p_exp) := by
    calc
      (radical u * radical v) ^ (3 * p_exp) = ((radical u * radical v) ^ 3) ^ p_exp :=
        pow_mul (radical u * radical v) 3 p_exp
      _ ≤ (R ^ 2) ^ p_exp := Nat.pow_le_pow_left huv p_exp
      _ = R ^ (2 * p_exp) := (pow_mul R 2 p_exp).symm
  have h2 : R ^ (2 * p_exp) < c ^ (2 * q_exp) := by
    calc
      R ^ (2 * p_exp) = (R ^ p_exp) * (R ^ p_exp) := by ring
      _ < (c ^ q_exp) * (c ^ q_exp) := mul_lt_mul_nat hR hR
      _ = c ^ (2 * q_exp) := by ring
  have hlt_c : (radical u * radical v) ^ (3 * p_exp) < c ^ (2 * q_exp) := lt_of_le_of_lt h1 h2
  have hlt_B : (radical u * radical v) ^ (3 * p_exp) < (B + 1) ^ (3 * p_exp) :=
    lt_of_lt_of_le (lt_of_lt_of_le hlt_c (Nat.pow_le_pow_left hc_max (2 * q_exp))) hB
  have hle_B : radical u * radical v ≤ B := by
    by_contra! hgt
    have hge : (B + 1) ^ (3 * p_exp) ≤ (radical u * radical v) ^ (3 * p_exp) :=
      Nat.pow_le_pow_left hgt (3 * p_exp)
    omega
  have hlt_2v : c ^ (2 * q_exp) < (2 * v) ^ (2 * q_exp) :=
    Nat.pow_lt_pow_left hc_2v (by omega)
  exact ⟨hle_B, lt_trans hlt_c hlt_2v⟩

/-- **Radical-Pigeonhole Lemma**: Every coprime triple `0 < a ≤ b`, `a + b = c ≤ C_max` with
`(radical (a * b * c)) ^ p_exp < c ^ q_exp` (`0 < q_exp ≤ p_exp`) produces a pair `(u, v)` with
`0 < u < v ≤ C_max`, `Nat.Coprime (radical u) (radical v)`, `radical u * radical v ≤ B`, and
`(radical u * radical v) ^ (3 * p_exp) < (2 * v) ^ (2 * q_exp)`. -/
theorem pigeonhole_pair {a b c B C_max p_exp q_exp : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b) (hab : Nat.Coprime a b)
    (habc : a + b = c) (hc_max : c ≤ C_max)
    (hq : 0 < q_exp) (hqp : q_exp ≤ p_exp)
    (hB : C_max ^ (2 * q_exp) ≤ (B + 1) ^ (3 * p_exp))
    (hR : (radical (a * b * c)) ^ p_exp < c ^ q_exp) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ v ≤ C_max ∧
      Nat.Coprime (radical u) (radical v) ∧
      radical u * radical v ≤ B ∧
      (radical u * radical v) ^ (3 * p_exp) < (2 * v) ^ (2 * q_exp) ∧
      ((u + v ≤ C_max ∧ (radical u * radical v * radical (u + v)) ^ p_exp < (u + v) ^ q_exp ∧
          (a, b, c) = (u, v, u + v)) ∨
        (0 < v - u ∧ (radical u * radical v * radical (v - u)) ^ p_exp < v ^ q_exp ∧
          (a, b, c) = (if u ≤ v - u then (u, v - u, v) else (v - u, u, v)))) := by
  have hlt_ab : a < b := by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact hlt
    · have ha1 : a = 1 := (Nat.coprime_self a).1 hab
      subst ha1
      have hc2 : c = 2 := by omega
      subst hc2
      have hrad2 : radical (1 * 1 * 2) = 2 := by simpa using radical_prime Nat.prime_two
      rw [hrad2] at hR
      have hge : 2 ^ q_exp ≤ 2 ^ p_exp := Nat.pow_le_pow_right (by omega) hqp
      omega
  set R := radical (a * b * c)
  have hR_eq : R = radical a * radical b * radical c := radical_triple_of_coprime ha hb hab habc
  have hac : Nat.Coprime a c := by rw [← habc]; exact Nat.coprime_self_add_right.2 hab
  have hbc : Nat.Coprime b c := by
    have hba : b + a = c := by omega
    rw [← hba]; exact Nat.coprime_self_add_right.2 hab.symm
  have hpig : (radical a * radical b) ^ 3 ≤ R ^ 2 ∨
      (radical a * radical c) ^ 3 ≤ R ^ 2 ∨
      (radical b * radical c) ^ 3 ≤ R ^ 2 := by
    by_contra! h
    obtain ⟨h1, h2, h3⟩ := h
    have hmul : (R ^ 2) * (R ^ 2) * (R ^ 2) <
        (radical a * radical b) ^ 3 * (radical a * radical c) ^ 3 *
          (radical b * radical c) ^ 3 :=
      mul_lt_mul_nat (mul_lt_mul_nat h1 h2) h3
    have heq : (radical a * radical b) ^ 3 * (radical a * radical c) ^ 3 *
        (radical b * radical c) ^ 3 = (R ^ 2) * (R ^ 2) * (R ^ 2) := by
      rw [hR_eq]; ring
    omega
  rcases hpig with hab3 | hac3 | hbc3
  · obtain ⟨hleB, hlt2v⟩ := rad_pair_bounds hab3 hR hc_max (by omega) hq hB
    refine ⟨a, b, ha, hlt_ab, by omega,
      (hab.coprime_dvd_left (radical_dvd a)).coprime_dvd_right (radical_dvd b),
      hleB, hlt2v, Or.inl ⟨by omega, ?_, ?_⟩⟩
    · simpa [habc, ← hR_eq] using hR
    · simp [habc]
  · obtain ⟨hleB, hlt2v⟩ := rad_pair_bounds hac3 hR hc_max (by omega) hq hB
    refine ⟨a, c, ha, by omega, hc_max,
      (hac.coprime_dvd_left (radical_dvd a)).coprime_dvd_right (radical_dvd c),
      hleB, hlt2v, Or.inr ⟨by omega, ?_, ?_⟩⟩
    · have hsub : c - a = b := by omega
      have hprod : radical a * radical c * radical b = R := by rw [hR_eq]; ring
      simpa [hsub, hprod] using hR
    · have hsub : c - a = b := by omega
      simp [hsub, hle]
  · obtain ⟨hleB, hlt2v⟩ := rad_pair_bounds hbc3 hR hc_max (by omega) hq hB
    refine ⟨b, c, hb, by omega, hc_max,
      (hbc.coprime_dvd_left (radical_dvd b)).coprime_dvd_right (radical_dvd c),
      hleB, hlt2v, Or.inr ⟨by omega, ?_, ?_⟩⟩
    · have hsub : c - b = a := by omega
      have hprod : radical b * radical c * radical a = R := by rw [hR_eq]; ring
      simpa [hsub, hprod] using hR
    · have hsub : c - b = a := by omega
      have hnle : ¬ (b ≤ a) := not_le.2 hlt_ab
      simp [hsub, hnle]

/-! ### Part 3: Pure Kernel-Primitive Primality, Buckets, Sharding, and Radical Lower Bound -/

/-- `blt a b` is `true` iff `a < b`, implemented directly via the kernel primitive `Nat.ble`. -/
@[inline] def blt (a b : ℕ) : Bool := Nat.ble (a + 1) b

lemma ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by
  simp [Nat.ble_eq]

lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  simp [Nat.beq_eq]

lemma blt_eq_true {a b : ℕ} : blt a b = true ↔ a < b := by
  simp [blt, Nat.ble_eq]

lemma blt_eq_false {a b : ℕ} : blt a b = false ↔ b ≤ a := by
  rw [← Bool.not_eq_true, blt_eq_true, not_lt]

lemma ble_eq_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq, not_le]

def noDivFrom : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, d, n =>
    cond (blt n (d * d)) true
      (cond (Nat.beq (n % d) 0) false (noDivFrom fuel (d + 1) n))

def checkPrime (n : ℕ) : Bool :=
  Nat.ble 2 n && noDivFrom n 2 n

def coversUpTo (B : ℕ) (ps : List ℕ) : Bool :=
  (List.range (B + 1)).all fun n =>
    blt n 2 || ps.any (fun p => Nat.beq (n % p) 0)

def isSortedLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => blt a b && isSortedLt (b :: rest)

def primesUpTo (B : ℕ) : List ℕ :=
  (List.range (B + 1)).filter checkPrime

lemma noDivFrom_sound : ∀ fuel d n, noDivFrom fuel d n = true →
    ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n)
  | 0, _, _, h => by simp [noDivFrom] at h
  | fuel + 1, d, n, h => by
    unfold noDivFrom at h
    cases hlt : blt n (d * d)
    · rw [hlt] at h
      cases hmod : Nat.beq (n % d) 0
      · rw [hmod] at h
        simp only [Bool.cond_false] at h
        have hmod_ne : n % d ≠ 0 := by
          intro h0
          have : Nat.beq (n % d) 0 = true := beq_iff.2 h0
          rw [this] at hmod
          cases hmod
        intro k hdk hkk
        rcases eq_or_lt_of_le hdk with rfl | hgt
        · exact fun hdvd => hmod_ne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact noDivFrom_sound fuel (d + 1) n h k hgt hkk
      · rw [hmod] at h
        simp at h
    · intro k hdk hkk
      have hnlt : n < d * d := blt_eq_true.1 hlt
      have hdd : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega

theorem checkPrime_sound {n : ℕ} (h : checkPrime n = true) : n.Prime := by
  simp only [checkPrime, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hn2, hnodiv⟩ := h
  by_contra hnp
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  exact noDivFrom_sound n 2 n hnodiv n.minFac hm_prime.two_le hm_sq (Nat.minFac_dvd n)

theorem coversUpTo_complete {B : ℕ} {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) (hcov : coversUpTo B ps = true) :
    ∀ q, q.Prime → q ≤ B → q ∈ ps := by
  intro q hq hqB
  unfold coversUpTo at hcov
  rw [List.all_eq_true] at hcov
  have hmem : q ∈ List.range (B + 1) := List.mem_range.2 (by omega)
  have hq_ok := hcov q hmem
  simp only [Bool.or_eq_true, blt_eq_true, List.any_eq_true, Nat.beq_eq] at hq_ok
  rcases hq_ok with hlt2 | ⟨p, hp_mem, hp_mod⟩
  · exact absurd hlt2 (not_lt.2 hq.two_le)
  · have hp_prime : p.Prime := hps p hp_mem
    have hp_dvd : p ∣ q := Nat.dvd_of_mod_eq_zero hp_mod
    rcases (Nat.dvd_prime hq).1 hp_dvd with rfl | rfl
    · exact absurd rfl hp_prime.ne_one
    · exact hp_mem

lemma isSortedLt_pairwise : ∀ ps : List ℕ, isSortedLt ps = true → List.Pairwise (· < ·) ps
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSortedLt, Bool.and_eq_true, blt_eq_true] at h
    have ih := isSortedLt_pairwise (b :: rest) h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.1 ih).1 x hx')

/-! ### Transparent Continuation Helpers -/

@[inline] def withNat {β : Type*} (x : ℕ) (k : ℕ → β) : β := k x

@[simp] lemma withNat_eq {β : Type*} (x : ℕ) (k : ℕ → β) : withNat x k = k x := rfl

@[inline] def withNatList {β : Type*} (xs : List ℕ) (k : List ℕ → β) : β := k xs

@[simp] lemma withNatList_eq {β : Type*} (xs : List ℕ) (k : List ℕ → β) :
    withNatList xs k = k xs := rfl

@[inline] def withBuckets {β : Type*} (bs : List (ℕ × List ℕ))
    (k : List (ℕ × List ℕ) → β) : β := k bs

@[simp] lemma withBuckets_eq {β : Type*} (bs : List (ℕ × List ℕ))
    (k : List (ℕ × List ℕ) → β) : withBuckets bs k = k bs := rfl

/-! ### Smooth-bucket generation, sharding, and completeness -/

def mulPows (C_max p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    cond (blt C_max cur) []
      (withNat (cur * p) fun nxt => cur :: mulPows C_max p fuel nxt)

def stepPrime (B C_max fuel p : ℕ) (buckets : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  buckets ++ buckets.filterMap fun (r, xs) =>
    withNat (r * p) fun rp =>
      cond (blt B rp) none
        (some (rp, xs.flatMap fun x =>
          withNat (x * p) fun xp => mulPows C_max p fuel xp))

def genBuckets (B C_max fuel : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [1])]
  | p :: ps =>
    withBuckets (genBuckets B C_max fuel ps) fun bs => stepPrime B C_max fuel p bs

def filterIdxMod {α : Type*} (K rem : ℕ) : ℕ → List α → List α
  | _, [] => []
  | i, x :: xs =>
    let rest := filterIdxMod K rem (i + 1) xs
    cond (Nat.beq (i % K) rem) (x :: rest) rest

lemma mem_filterIdxMod {α : Type*} {K : ℕ} (hK : 0 < K) :
    ∀ (i : ℕ) (xs : List α) (x : α), x ∈ xs →
      ∃ rem < K, x ∈ filterIdxMod K rem i xs
  | _, [], _, h => by simp at h
  | i, y :: ys, x, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · refine ⟨i % K, Nat.mod_lt i hK, ?_⟩
      simp [filterIdxMod]
    · obtain ⟨rem, hremK, hmem'⟩ := mem_filterIdxMod hK (i + 1) ys x hmem
      refine ⟨rem, hremK, ?_⟩
      unfold filterIdxMod
      cases Nat.beq (i % K) rem <;> simp [hmem']

lemma mem_mulPows {C_max p : ℕ} (hp : 2 ≤ p) :
    ∀ (fuel cur j : ℕ), cur * p ^ j ≤ C_max → C_max < cur * 2 ^ fuel →
      cur * p ^ j ∈ mulPows C_max p fuel cur
  | 0, cur, j, hle, hgt => by
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p (by omega)
    have h2 : cur ≤ cur * p ^ j := Nat.le_mul_of_pos_right cur h1
    simp at hgt
    omega
  | fuel + 1, cur, j, hle, hgt => by
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p (by omega)
    have hcur_le : cur ≤ C_max := le_trans (Nat.le_mul_of_pos_right cur h1) hle
    have hblt : blt C_max cur = false := blt_eq_false.2 hcur_le
    unfold mulPows
    rw [hblt]
    simp only [Bool.cond_false, withNat_eq]
    rcases j with _ | j'
    · simp
    · refine List.mem_cons_of_mem cur ?_
      have hle' : (cur * p) * p ^ j' ≤ C_max := by
        simpa [pow_succ', ← mul_assoc] using hle
      have hgt' : C_max < (cur * p) * 2 ^ fuel := by
        have h2p : cur * 2 * 2 ^ fuel ≤ (cur * p) * 2 ^ fuel :=
          Nat.mul_le_mul_right (2 ^ fuel) (Nat.mul_le_mul_left cur hp)
        have heq : cur * 2 ^ (fuel + 1) = cur * 2 * 2 ^ fuel := by ring
        omega
      simpa [pow_succ', ← mul_assoc] using mem_mulPows hp fuel (cur * p) j' hle' hgt'

theorem mem_genBuckets {B C_max fuel : ℕ} (hfuel : C_max < 2 ^ fuel) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) →
      ∀ n : ℕ, 1 ≤ n → n ≤ C_max → radical n ≤ B →
        (∀ q, q.Prime → q ∣ n → q ∈ ps) →
        ∃ xs : List ℕ, (radical n, xs) ∈ genBuckets B C_max fuel ps ∧ n ∈ xs
  | [], _, n, _, _, _, hdivs => by
    have hn_eq : n = 1 := by
      by_contra hne
      have hm_prime : n.minFac.Prime := Nat.minFac_prime hne
      exact List.not_mem_nil (hdivs n.minFac hm_prime (Nat.minFac_dvd n))
    subst hn_eq
    exact ⟨[1], by simp [genBuckets], by simp⟩
  | p :: ps, hps, n, hn1, hnC, hradB, hdivs => by
    have hp : p.Prime := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    by_cases hpdvd : p ∣ n
    · obtain ⟨k, m, hnot_dvd, hnm_eq⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
      have hk1 : 1 ≤ k := by
        rcases k with _ | k'
        · exfalso
          simp at hnm_eq
          subst hnm_eq
          exact hnot_dvd hpdvd
        · omega
      have hm1 : 1 ≤ m := by
        rcases m with _ | m'
        · exfalso; simp at hnm_eq; omega
        · omega
      have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hmC : m ≤ C_max := by
        have hmn : m ≤ n := by
          rw [hnm_eq, mul_comm]
          exact Nat.le_mul_of_pos_right m hpk1
        exact le_trans hmn hnC
      have hcop_mpk : Nat.Coprime m (p ^ k) :=
        ((hp.coprime_iff_not_dvd.2 hnot_dvd).pow_left k).symm
      have hrad_n : radical n = radical m * p := by
        have hnm' : n = m * p ^ k := by rw [hnm_eq, mul_comm]
        rw [hnm', radical_mul_of_coprime hcop_mpk (by omega) (by omega),
          radical_pow (by omega), radical_prime hp]
      have hrad_mB : radical m ≤ B := by
        have : radical m ≤ radical m * p := Nat.le_mul_of_pos_right _ hp.pos
        omega
      have hdivs_m : ∀ q, q.Prime → q ∣ m → q ∈ ps := by
        intro q hq hqm
        have hqn : q ∣ n := by
          rw [hnm_eq]
          exact dvd_mul_of_dvd_right hqm (p ^ k)
        have hmem := hdivs q hq hqn
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hq_ps
        · exact (hnot_dvd hqm).elim
        · exact hq_ps
      obtain ⟨xs, hxs_mem, hm_mem⟩ := mem_genBuckets hfuel ps hps' m hm1 hmC hrad_mB hdivs_m
      refine ⟨xs.flatMap (fun x => mulPows C_max p fuel (x * p)), ?_, ?_⟩
      · unfold genBuckets stepPrime
        simp only [withBuckets_eq, withNat_eq]
        refine List.mem_append_right _ ?_
        rw [List.mem_filterMap]
        refine ⟨(radical m, xs), hxs_mem, ?_⟩
        have hblt : blt B (radical m * p) = false := blt_eq_false.2 (hrad_n ▸ hradB)
        simp [hblt, hrad_n]
      · rw [List.mem_flatMap]
        refine ⟨m, hm_mem, ?_⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        have heq : (m * p) * p ^ j = n := by rw [hnm_eq]; ring
        have hle_j : (m * p) * p ^ j ≤ C_max := by omega
        have hgt_j : C_max < (m * p) * 2 ^ fuel := by
          have hmp1 : 1 ≤ m * p := Nat.mul_pos hm1 hp.pos
          have : 2 ^ fuel ≤ (m * p) * 2 ^ fuel := Nat.le_mul_of_pos_left (2 ^ fuel) hmp1
          omega
        have hmem_pow := mem_mulPows hp.two_le fuel (m * p) j hle_j hgt_j
        simpa [heq] using hmem_pow
    · have hdivs' : ∀ q, q.Prime → q ∣ n → q ∈ ps := by
        intro q hq hqn
        have hmem := hdivs q hq hqn
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hq_ps
        · exact (hpdvd hqn).elim
        · exact hq_ps
      obtain ⟨xs, hxs_mem, hn_mem⟩ := mem_genBuckets hfuel ps hps' n hn1 hnC hradB hdivs'
      refine ⟨xs, ?_, hn_mem⟩
      unfold genBuckets stepPrime
      simp only [withBuckets_eq]
      exact List.mem_append_left _ hxs_mem

/-! ### Unboxed GCD non-coprimality witness & early-exiting `radGeAux` -/

def gcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => withNat (a % b) fun r => gcdAux fuel b r

/-- Returns `true` only when `gcdAux` exhibits an explicit common divisor `g ≥ 2` of `a` and `b`. -/
def notCoprimeByGcd (fuel a b : ℕ) : Bool :=
  withNat (gcdAux fuel a b) fun g =>
    Nat.ble 2 g && Nat.beq (a % g) 0 && Nat.beq (b % g) 0

theorem notCoprimeByGcd_sound {fuel a b : ℕ} (h : notCoprimeByGcd fuel a b = true) :
    ¬ Nat.Coprime a b := by
  unfold notCoprimeByGcd at h
  simp only [withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨hg2, ha_mod⟩, hb_mod⟩ := h
  intro hcop
  have hdvd : gcdAux fuel a b ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha_mod) (Nat.dvd_of_mod_eq_zero hb_mod)
  rw [hcop] at hdvd
  have hle1 : gcdAux fuel a b ≤ 1 := Nat.le_of_dvd (by omega) hdvd
  omega

def rootFloorBits (target p_exp : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc + 1
  | b + 1, acc =>
    let tryVal := acc + 2 ^ b
    cond (blt (tryVal ^ p_exp) target)
      (rootFloorBits target p_exp b tryVal)
      (rootFloorBits target p_exp b acc)

def rootCeil (c_val p_exp q_exp : ℕ) : ℕ :=
  rootFloorBits (c_val ^ q_exp) p_exp 25 0

def stripPow (p : ℕ) : ℕ → ℕ → ℕ
  | 0, rem => rem
  | fuel + 1, rem =>
    cond (Nat.beq (rem % p) 0) (withNat (rem / p) fun q => stripPow p fuel q) rem

lemma stripPow_spec (p : ℕ) : ∀ fuel rem : ℕ, ∃ k : ℕ, rem = p ^ k * stripPow p fuel rem
  | 0, rem => ⟨0, by simp [stripPow]⟩
  | fuel + 1, rem => by
    unfold stripPow
    cases hmod : Nat.beq (rem % p) 0
    · simp only [Bool.cond_false]
      exact ⟨0, by simp⟩
    · simp only [Bool.cond_true, withNat_eq]
      have hdvd : p ∣ rem := Nat.dvd_of_mod_eq_zero (beq_iff.1 hmod)
      obtain ⟨k, hk⟩ := stripPow_spec p fuel (rem / p)
      refine ⟨k + 1, ?_⟩
      have hmul : p * (rem / p) = p * (p ^ k * stripPow p fuel (rem / p)) :=
        congrArg (p * ·) hk
      calc
        rem = p * (rem / p) := (Nat.mul_div_cancel' hdvd).symm
        _ = p * (p ^ k * stripPow p fuel (rem / p)) := hmul
        _ = p ^ (k + 1) * stripPow p fuel (rem / p) := by ring

def radGeAux (r_uv radBound P_max fuel : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], rw_acc, rem =>
    cond (Nat.beq rem 1) (Nat.ble radBound (r_uv * rw_acc))
      (cond (blt (P_max * P_max) rem) false
        (Nat.ble radBound (r_uv * rw_acc * rem)))
  | p :: ps, rw_acc, rem =>
    cond (Nat.beq rem 1) (Nat.ble radBound (r_uv * rw_acc))
      (cond (Nat.ble radBound (r_uv * rw_acc * p)) true
        (cond (blt rem (p * p)) (Nat.ble radBound (r_uv * rw_acc * rem))
          (cond (Nat.beq (rem % p) 0)
            (withNat (rw_acc * p) fun rw_acc' =>
              cond (Nat.ble radBound (r_uv * rw_acc')) true
                (withNat (stripPow p fuel rem) fun rem' =>
                  cond (Nat.beq rem' 0 || Nat.beq (rem' % p) 0) false
                    (radGeAux r_uv radBound P_max fuel ps rw_acc' rem')))
            (radGeAux r_uv radBound P_max fuel ps rw_acc rem))))

theorem radGeAux_sound {r_uv radBound P_max fuel : ℕ}
    {psFull : List ℕ}
    (hps_prime : ∀ p ∈ psFull, p.Prime)
    (hps_cov : ∀ q, q.Prime → q ≤ P_max → q ∈ psFull) :
    ∀ (seen ps : List ℕ) (rw_acc rem w : ℕ),
      seen ++ ps = psFull →
      List.Pairwise (· < ·) psFull →
      (∀ p ∈ ps, p ≤ P_max) →
      1 ≤ rem →
      rw_acc * radical rem = radical w →
      (∀ q ∈ seen, ¬ (q ∣ rem)) →
      radGeAux r_uv radBound P_max fuel ps rw_acc rem = true →
      radBound ≤ r_uv * radical w := by
  intro seen ps
  induction ps generalizing seen with
  | nil =>
    intro rw_acc rem w hcat _ _ hrem1 hrad_eq hseen hok
    unfold radGeAux at hok
    simp only [List.append_nil] at hcat
    subst hcat
    cases hrem1_eq : Nat.beq rem 1
    · rw [hrem1_eq, Bool.cond_false] at hok
      have hrem_ne1 : rem ≠ 1 := fun h => by
        have : Nat.beq rem 1 = true := beq_iff.2 h
        rw [this] at hrem1_eq; cases hrem1_eq
      cases hgt : blt (P_max * P_max) rem
      · rw [hgt, Bool.cond_false, Nat.ble_eq] at hok
        have hrem_le : rem ≤ P_max * P_max := blt_eq_false.1 hgt
        have hrem_prime : rem.Prime := by
          by_contra hnp
          have hm_prime : rem.minFac.Prime := Nat.minFac_prime hrem_ne1
          have hm_sq : rem.minFac * rem.minFac ≤ rem := by
            simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < rem) hnp
          have hm_le : rem.minFac ≤ P_max := by nlinarith
          exact hseen rem.minFac (hps_cov rem.minFac hm_prime hm_le) (Nat.minFac_dvd rem)
        have hrad_rem : radical rem = rem := radical_prime hrem_prime
        calc
          radBound ≤ r_uv * rw_acc * rem := hok
          _ = r_uv * (rw_acc * radical rem) := by rw [hrad_rem]; ring
          _ = r_uv * radical w := by rw [hrad_eq]
      · rw [hgt] at hok; simp at hok
    · rw [hrem1_eq, Bool.cond_true, Nat.ble_eq] at hok
      have heq1 : rem = 1 := beq_iff.1 hrem1_eq
      subst heq1
      simpa [← hrad_eq] using hok
  | cons p ps ih =>
    intro rw_acc rem w hcat hsorted hp_leP hrem1 hrad_eq hseen hok
    have hp_in_full : p ∈ psFull := by
      rw [← hcat]
      exact List.mem_append_right _ List.mem_cons_self
    have hp_prime : p.Prime := hps_prime p hp_in_full
    have hp_le_max : p ≤ P_max := hp_leP p List.mem_cons_self
    have hno_lt_p : ∀ q, q.Prime → q < p → ¬ (q ∣ rem) := by
      intro q hq hqp
      have hq_in : q ∈ psFull := hps_cov q hq (by omega)
      rw [← hcat, List.mem_append] at hq_in
      rcases hq_in with hq_seen | hq_tail
      · exact hseen q hq_seen
      · exfalso
        have hpw_tail : List.Pairwise (· < ·) (p :: ps) := by
          rw [← hcat] at hsorted
          exact (List.pairwise_append.1 hsorted).2.1
        simp only [List.mem_cons] at hq_tail
        rcases hq_tail with rfl | hq_ps
        · omega
        · exact absurd ((List.pairwise_cons.1 hpw_tail).1 q hq_ps) (by omega)
    unfold radGeAux at hok
    cases hrem1_eq : Nat.beq rem 1
    · rw [hrem1_eq, Bool.cond_false] at hok
      have hrem_ne1 : rem ≠ 1 := fun h => by
        have : Nat.beq rem 1 = true := beq_iff.2 h
        rw [this] at hrem1_eq; cases hrem1_eq
      cases hbp : Nat.ble radBound (r_uv * rw_acc * p)
      · rw [hbp, Bool.cond_false] at hok
        cases hsq : blt rem (p * p)
        · rw [hsq, Bool.cond_false] at hok
          cases hmod : Nat.beq (rem % p) 0
          · -- `¬ (p ∣ rem)`
            rw [hmod, Bool.cond_false] at hok
            have hp_not_dvd : ¬ (p ∣ rem) := fun hd => by
              have : Nat.beq (rem % p) 0 = true := beq_iff.2 (Nat.mod_eq_zero_of_dvd hd)
              rw [this] at hmod; cases hmod
            have hseen' : ∀ q ∈ seen ++ [p], ¬ (q ∣ rem) := by
              intro q hq
              rw [List.mem_append, List.mem_singleton] at hq
              rcases hq with hq_s | rfl
              · exact hseen q hq_s
              · exact hp_not_dvd
            have hcat' : (seen ++ [p]) ++ ps = psFull := by simp [hcat]
            exact ih (seen ++ [p]) rw_acc rem w hcat' hsorted
              (fun x hx => hp_leP x (List.mem_cons_of_mem p hx))
              hrem1 hrad_eq hseen' hok
          · -- `p ∣ rem`
            rw [hmod, Bool.cond_true, withNat_eq] at hok
            have hp_dvd : p ∣ rem := Nat.dvd_of_mod_eq_zero (beq_iff.1 hmod)
            cases hbp2 : Nat.ble radBound (r_uv * (rw_acc * p))
            · rw [hbp2, Bool.cond_false, withNat_eq] at hok
              set rem' := stripPow p fuel rem
              cases hbad : (Nat.beq rem' 0 || Nat.beq (rem' % p) 0)
              · rw [hbad, Bool.cond_false] at hok
                simp only [Bool.or_eq_false_iff] at hbad
                have hrem'_ne0 : rem' ≠ 0 := fun h => by
                  have : Nat.beq rem' 0 = true := beq_iff.2 h
                  rw [this] at hbad; exact absurd hbad.1 (by decide)
                have hp_not_dvd' : ¬ (p ∣ rem') := fun hd => by
                  have : Nat.beq (rem' % p) 0 = true := beq_iff.2 (Nat.mod_eq_zero_of_dvd hd)
                  rw [this] at hbad; exact absurd hbad.2 (by decide)
                obtain ⟨k, hk_eq⟩ := stripPow_spec p fuel rem
                have hk1 : 1 ≤ k := by
                  rcases k with _ | k'
                  · exfalso
                    simp at hk_eq
                    have hpd' : p ∣ rem' := by simpa [rem', ← hk_eq] using hp_dvd
                    exact hp_not_dvd' hpd'
                  · omega
                have hcop_pk : Nat.Coprime (p ^ k) rem' :=
                  (hp_prime.coprime_iff_not_dvd.2 hp_not_dvd').pow_left k
                have hrad_rem : radical rem = p * radical rem' := by
                  rw [hk_eq, radical_mul_of_coprime hcop_pk (pow_ne_zero k hp_prime.ne_zero) hrem'_ne0,
                    radical_pow (by omega), radical_prime hp_prime]
                have hrad_eq' : (rw_acc * p) * radical rem' = radical w := by
                  calc
                    (rw_acc * p) * radical rem' = rw_acc * (p * radical rem') := by ring
                    _ = rw_acc * radical rem := by rw [← hrad_rem]
                    _ = radical w := hrad_eq
                have hseen' : ∀ q ∈ seen ++ [p], ¬ (q ∣ rem') := by
                  intro q hq hdvd'
                  rw [List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq_s | rfl
                  · exact hseen q hq_s (hk_eq ▸ dvd_mul_of_dvd_right hdvd' (p ^ k))
                  · exact hp_not_dvd' hdvd'
                have hcat' : (seen ++ [p]) ++ ps = psFull := by simp [hcat]
                exact ih (seen ++ [p]) (rw_acc * p) rem' w hcat' hsorted
                  (fun x hx => hp_leP x (List.mem_cons_of_mem p hx))
                  (Nat.pos_of_ne_zero hrem'_ne0) hrad_eq' hseen' hok
              · rw [hbad] at hok; simp at hok
            · have hp_mem : p ∈ rem.primeFactors :=
                Nat.mem_primeFactors.2 ⟨hp_prime, hp_dvd, by omega⟩
              have hp_le_rad : p ≤ radical rem :=
                Nat.le_of_dvd (radical_pos rem) (Finset.dvd_prod_of_mem id hp_mem)
              calc
                radBound ≤ r_uv * (rw_acc * p) := ble_iff.1 hbp2
                _ = r_uv * rw_acc * p := by ring
                _ ≤ r_uv * rw_acc * radical rem := Nat.mul_le_mul_left (r_uv * rw_acc) hp_le_rad
                _ = r_uv * (rw_acc * radical rem) := by ring
                _ = r_uv * radical w := by rw [hrad_eq]
        · rw [hsq, Bool.cond_true, Nat.ble_eq] at hok
          have hrem_lt_sq : rem < p * p := blt_eq_true.1 hsq
          have hrem_prime : rem.Prime := by
            by_contra hnp
            have hm_prime : rem.minFac.Prime := Nat.minFac_prime hrem_ne1
            have hm_sq : rem.minFac * rem.minFac ≤ rem := by
              simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < rem) hnp
            have hm_lt_p : rem.minFac < p := by nlinarith
            exact hno_lt_p rem.minFac hm_prime hm_lt_p (Nat.minFac_dvd rem)
          have hrad_rem : radical rem = rem := radical_prime hrem_prime
          calc
            radBound ≤ r_uv * rw_acc * rem := hok
            _ = r_uv * (rw_acc * radical rem) := by rw [hrad_rem]; ring
            _ = r_uv * radical w := by rw [hrad_eq]
      · have hm_prime : rem.minFac.Prime := Nat.minFac_prime hrem_ne1
        have hm_ge_p : p ≤ rem.minFac := by
          by_contra! hlt
          exact hno_lt_p rem.minFac hm_prime hlt (Nat.minFac_dvd rem)
        have hm_mem : rem.minFac ∈ rem.primeFactors :=
          Nat.mem_primeFactors.2 ⟨hm_prime, Nat.minFac_dvd rem, by omega⟩
        have hm_le_rad : rem.minFac ≤ radical rem :=
          Nat.le_of_dvd (radical_pos rem) (Finset.dvd_prod_of_mem id hm_mem)
        have hp_le_rad : p ≤ radical rem := le_trans hm_ge_p hm_le_rad
        calc
          radBound ≤ r_uv * rw_acc * p := ble_iff.1 hbp
          _ ≤ r_uv * rw_acc * radical rem := Nat.mul_le_mul_left (r_uv * rw_acc) hp_le_rad
          _ = r_uv * (rw_acc * radical rem) := by ring
          _ = r_uv * radical w := by rw [hrad_eq]
    · rw [hrem1_eq, Bool.cond_true, Nat.ble_eq] at hok
      have heq1 : rem = 1 := beq_iff.1 hrem1_eq
      subst heq1
      simpa [← hrad_eq] using hok

/-! ### Part 4: Full Sharded Pair Checker and Master Completeness Theorem -/

def eqTriple (t1 t2 : ℕ × ℕ × ℕ) : Bool :=
  Nat.beq t1.1 t2.1 && Nat.beq t1.2.1 t2.2.1 && Nat.beq t1.2.2 t2.2.2

def memTriple (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | x :: xs => cond (eqTriple t x) true (memTriple t xs)

lemma memTriple_sound {t : ℕ × ℕ × ℕ} : ∀ {xs : List (ℕ × ℕ × ℕ)},
    memTriple t xs = true → t ∈ xs
  | [], h => by simp [memTriple] at h
  | x :: xs, h => by
    unfold memTriple at h
    cases heq : eqTriple t x
    · rw [heq, Bool.cond_false] at h
      exact List.mem_cons_of_mem x (memTriple_sound h)
    · simp only [eqTriple, Bool.and_eq_true, Nat.beq_eq] at heq
      rcases t with ⟨a1, b1, c1⟩
      rcases x with ⟨a2, b2, c2⟩
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact List.mem_cons_self

def checkWExact (r_uv w c_val p_exp q_exp P_max fuel : ℕ) (ps : List ℕ) : Bool :=
  cond (Nat.beq w 0) true
    (withNat (rootCeil c_val p_exp q_exp) fun t =>
      Nat.ble (c_val ^ q_exp) (t ^ p_exp) && radGeAux r_uv t P_max fuel ps 1 w)

def checkPairsShard (B C_max p_exp q_exp P_max fuel : ℕ)
    (psCheck : List ℕ) (allowed : List (ℕ × ℕ × ℕ))
    (uBuckets vBuckets : List (ℕ × List ℕ)) : Bool :=
  uBuckets.all fun (ru, us) =>
    vBuckets.all fun (rv, vs) =>
      withNat (ru * rv) fun r_uv =>
        cond (blt B r_uv) true
          (cond (notCoprimeByGcd 24 ru rv) true
            (withNat (r_uv ^ (3 * p_exp)) fun lhs_min =>
              vs.all fun v =>
                cond (Nat.ble ((2 * v) ^ (2 * q_exp)) lhs_min) true
                  (withNat (rootCeil v p_exp q_exp) fun tv =>
                    withNat (rootCeil (2 * v) p_exp q_exp) fun t2v =>
                      cond (Nat.ble (v ^ q_exp) (tv ^ p_exp) &&
                            Nat.ble ((2 * v) ^ q_exp) (t2v ^ p_exp))
                        (us.all fun u =>
                          cond (Nat.ble v u) true
                            (withNat (u + v) fun s =>
                              withNat (v - u) fun w =>
                                let okSum :=
                                  cond (blt C_max s) true
                                    (cond (radGeAux r_uv t2v P_max fuel psCheck 1 s) true
                                      (cond (checkWExact r_uv s s p_exp q_exp P_max fuel psCheck) true
                                        (memTriple (u, v, s) allowed)))
                                let okDiff :=
                                  cond (Nat.beq w 0) true
                                    (cond (radGeAux r_uv tv P_max fuel psCheck 1 w) true
                                      (let pair := cond (Nat.ble u w) (u, w, v) (w, u, v)
                                       memTriple pair allowed))
                                okSum && okDiff))
                        false)))

def runVerifyHeaderOn (B C_max p_exp q_exp P_max fuel : ℕ) (psB psCheck : List ℕ) : Bool :=
  blt 0 q_exp &&
  Nat.ble q_exp p_exp &&
  blt C_max (2 ^ fuel) &&
  Nat.ble (C_max ^ (2 * q_exp)) ((B + 1) ^ (3 * p_exp)) &&
  psB.all checkPrime &&
  coversUpTo B psB &&
  isSortedLt psCheck &&
  psCheck.all checkPrime &&
  coversUpTo P_max psCheck &&
  (psCheck.all fun p => Nat.ble p P_max)

def runVerifyShardOn (B C_max p_exp q_exp P_max fuel K rem : ℕ)
    (psCheck : List ℕ) (buckets : List (ℕ × List ℕ))
    (allowed : List (ℕ × ℕ × ℕ)) : Bool :=
  checkPairsShard B C_max p_exp q_exp P_max fuel psCheck allowed
    (filterIdxMod K rem 0 buckets) buckets

def runVerifyHeader (B C_max p_exp q_exp P_max fuel : ℕ) : Bool :=
  runVerifyHeaderOn B C_max p_exp q_exp P_max fuel (primesUpTo B) (primesUpTo P_max)

def runVerifyShard (B C_max p_exp q_exp P_max fuel K rem : ℕ)
    (allowed : List (ℕ × ℕ × ℕ)) : Bool :=
  runVerifyShardOn B C_max p_exp q_exp P_max fuel K rem
    (primesUpTo P_max) (genBuckets B C_max fuel (primesUpTo B)) allowed

def runVerify (B C_max p_exp q_exp P_max fuel : ℕ) (allowed : List (ℕ × ℕ × ℕ)) : Bool :=
  runVerifyHeader B C_max p_exp q_exp P_max fuel &&
  runVerifyShard B C_max p_exp q_exp P_max fuel 1 0 allowed

/-- **Master Sharded Completeness Theorem (with Pre-Materialized Tables)**:
Whenever `runVerifyHeaderOn` holds on `(psB, psCheck)`, `genBuckets B C_max fuel psB = buckets`,
and every shard `rem < K` (`0 < K`) passes `runVerifyShardOn`, *every* coprime positive triple
`(a, b, c)` with `a ≤ b`, `a + b = c ≤ C_max`, and `(radical (a * b * c)) ^ p_exp < c ^ q_exp`
belongs to `allowed`. -/
theorem runVerifyShardsOn_complete {B C_max p_exp q_exp P_max fuel K : ℕ}
    {psB psCheck : List ℕ} {buckets : List (ℕ × List ℕ)}
    {allowed : List (ℕ × ℕ × ℕ)} (hK : 0 < K)
    (hhdr : runVerifyHeaderOn B C_max p_exp q_exp P_max fuel psB psCheck = true)
    (hbuckets : genBuckets B C_max fuel psB = buckets)
    (hshards : ∀ rem < K,
      runVerifyShardOn B C_max p_exp q_exp P_max fuel K rem psCheck buckets allowed = true)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b) (hab : Nat.Coprime a b)
    (habc : a + b = c) (hc_max : c ≤ C_max)
    (hR : (radical (a * b * c)) ^ p_exp < c ^ q_exp) :
    (a, b, c) ∈ allowed := by
  subst hbuckets
  unfold runVerifyHeaderOn at hhdr
  simp only [Bool.and_eq_true, blt_eq_true, Nat.ble_eq, List.all_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hqp⟩, hfuel⟩, hB⟩, hpsB_p⟩, hpsB_cov⟩,
    hpsC_sort⟩, hpsC_p⟩, hpsC_cov⟩, hpsC_le⟩
  have hpsB_prime : ∀ p ∈ psB, p.Prime := fun p hp => checkPrime_sound (hpsB_p p hp)
  have hpsB_comp : ∀ q, q.Prime → q ≤ B → q ∈ psB := coversUpTo_complete hpsB_prime hpsB_cov
  have hpsC_prime : ∀ p ∈ psCheck, p.Prime := fun p hp => checkPrime_sound (hpsC_p p hp)
  have hpsC_comp : ∀ q, q.Prime → q ≤ P_max → q ∈ psCheck :=
    coversUpTo_complete hpsC_prime hpsC_cov
  have hpsC_pw : List.Pairwise (· < ·) psCheck := isSortedLt_pairwise psCheck hpsC_sort
  obtain ⟨u, v, hu, huv_lt, hv_max, hcop_ruv, hruv_leB, hruv_lt2v, hcase⟩ :=
    pigeonhole_pair ha hb hle hab habc hc_max hq hqp hB hR
  have hru_leB : radical u ≤ B :=
    le_trans (Nat.le_mul_of_pos_right _ (radical_pos v)) hruv_leB
  have hrv_leB : radical v ≤ B :=
    le_trans (Nat.le_mul_of_pos_left _ (radical_pos u)) hruv_leB
  have hu_divs : ∀ q, q.Prime → q ∣ u → q ∈ psB := by
    intro q hqprime hqu
    have hqmem : q ∈ u.primeFactors := Nat.mem_primeFactors.2 ⟨hqprime, hqu, hu.ne'⟩
    have hqle : q ≤ radical u :=
      Nat.le_of_dvd (radical_pos u) (Finset.dvd_prod_of_mem id hqmem)
    exact hpsB_comp q hqprime (le_trans hqle hru_leB)
  have hv_divs : ∀ q, q.Prime → q ∣ v → q ∈ psB := by
    intro q hqprime hqv
    have hqmem : q ∈ v.primeFactors := Nat.mem_primeFactors.2 ⟨hqprime, hqv, (by omega)⟩
    have hqle : q ≤ radical v :=
      Nat.le_of_dvd (radical_pos v) (Finset.dvd_prod_of_mem id hqmem)
    exact hpsB_comp q hqprime (le_trans hqle hrv_leB)
  obtain ⟨us, hus_mem, hu_in⟩ :=
    mem_genBuckets hfuel psB hpsB_prime u hu (by omega) hru_leB hu_divs
  obtain ⟨vs, hvs_mem, hv_in⟩ :=
    mem_genBuckets hfuel psB hpsB_prime v (by omega) hv_max hrv_leB hv_divs
  obtain ⟨rem, hremK, hus_shard⟩ := mem_filterIdxMod hK 0 _ (radical u, us) hus_mem
  have hpairs := hshards rem hremK
  unfold runVerifyShardOn checkPairsShard at hpairs
  simp only [withNatList_eq, withBuckets_eq, withNat_eq] at hpairs
  rw [List.all_eq_true] at hpairs
  have hrow := hpairs (radical u, us) hus_shard
  rw [List.all_eq_true] at hrow
  have hcell := hrow (radical v, vs) hvs_mem
  dsimp only at hcell
  have hbB : blt B (radical u * radical v) = false := blt_eq_false.2 hruv_leB
  have hncop : notCoprimeByGcd 24 (radical u) (radical v) = false := by
    cases h : notCoprimeByGcd 24 (radical u) (radical v)
    · rfl
    · exact absurd hcop_ruv (notCoprimeByGcd_sound h)
  rw [hbB, Bool.cond_false, hncop, Bool.cond_false, List.all_eq_true] at hcell
  have hv_ok := hcell v hv_in
  have hb2v : Nat.ble ((2 * v) ^ (2 * q_exp)) ((radical u * radical v) ^ (3 * p_exp)) = false :=
    ble_eq_false.2 hruv_lt2v
  rw [hb2v, Bool.cond_false] at hv_ok
  set tv := rootCeil v p_exp q_exp
  set t2v := rootCeil (2 * v) p_exp q_exp
  cases hroots : (Nat.ble (v ^ q_exp) (tv ^ p_exp) && Nat.ble ((2 * v) ^ q_exp) (t2v ^ p_exp))
  · rw [hroots] at hv_ok; simp at hv_ok
  · rw [hroots, Bool.cond_true, List.all_eq_true] at hv_ok
    simp only [Bool.and_eq_true, Nat.ble_eq] at hroots
    obtain ⟨htv_pow, ht2v_pow⟩ := hroots
    have hu_ok := hv_ok u hu_in
    have hbv_u : Nat.ble v u = false := ble_eq_false.2 huv_lt
    rw [hbv_u, Bool.cond_false, Bool.and_eq_true] at hu_ok
    obtain ⟨hokSum, hokDiff⟩ := hu_ok
    rcases hcase with ⟨hs_leC, hs_rad_lt, habc_eq⟩ | ⟨hw_pos, hw_rad_lt, habc_eq⟩
    · -- Sum branch: `s = u + v`
      have hbsC : blt C_max (u + v) = false := blt_eq_false.2 hs_leC
      rw [hbsC, Bool.cond_false] at hokSum
      have hn_t2v : radGeAux (radical u * radical v) t2v P_max fuel psCheck 1 (u + v) = false := by
        cases hge : radGeAux (radical u * radical v) t2v P_max fuel psCheck 1 (u + v)
        · rfl
        · exfalso
          have hbound := radGeAux_sound hpsC_prime hpsC_comp [] psCheck 1 (u + v) (u + v)
            rfl hpsC_pw hpsC_le (by omega) (one_mul _) (by simp) hge
          have hp1 : t2v ^ p_exp ≤ (radical u * radical v * radical (u + v)) ^ p_exp :=
            Nat.pow_le_pow_left hbound p_exp
          have hp2 : (u + v) ^ q_exp < (2 * v) ^ q_exp :=
            Nat.pow_lt_pow_left (by omega) (by omega)
          omega
      rw [hn_t2v, Bool.cond_false] at hokSum
      have hn_ex : checkWExact (radical u * radical v) (u + v) (u + v) p_exp q_exp P_max fuel
          psCheck = false := by
        cases hex : checkWExact (radical u * radical v) (u + v) (u + v) p_exp q_exp P_max fuel
            psCheck
        · rfl
        · exfalso
          unfold checkWExact at hex
          have hbz : Nat.beq (u + v) 0 = false := by
            rw [← Bool.not_eq_true, Nat.beq_eq]; omega
          rw [hbz, Bool.cond_false, withNat_eq, Bool.and_eq_true, Nat.ble_eq] at hex
          obtain ⟨ht_pow, hge⟩ := hex
          have hbound := radGeAux_sound hpsC_prime hpsC_comp [] psCheck 1 (u + v) (u + v)
            rfl hpsC_pw hpsC_le (by omega) (one_mul _) (by simp) hge
          have hp1 : (rootCeil (u + v) p_exp q_exp) ^ p_exp ≤
              (radical u * radical v * radical (u + v)) ^ p_exp :=
            Nat.pow_le_pow_left hbound p_exp
          omega
      rw [hn_ex, Bool.cond_false] at hokSum
      simpa [habc_eq] using memTriple_sound hokSum
    · -- Diff branch: `w = v - u`
      have hbw0 : Nat.beq (v - u) 0 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; omega
      rw [hbw0, Bool.cond_false] at hokDiff
      have hn_tv : radGeAux (radical u * radical v) tv P_max fuel psCheck 1 (v - u) = false := by
        cases hge : radGeAux (radical u * radical v) tv P_max fuel psCheck 1 (v - u)
        · rfl
        · exfalso
          have hbound := radGeAux_sound hpsC_prime hpsC_comp [] psCheck 1 (v - u) (v - u)
            rfl hpsC_pw hpsC_le hw_pos (one_mul _) (by simp) hge
          have hp1 : tv ^ p_exp ≤ (radical u * radical v * radical (v - u)) ^ p_exp :=
            Nat.pow_le_pow_left hbound p_exp
          omega
      rw [hn_tv, Bool.cond_false] at hokDiff
      have hpair_mem := memTriple_sound hokDiff
      have hpair_eq : (cond (Nat.ble u (v - u)) (u, v - u, v) (v - u, u, v)) =
          (if u ≤ v - u then (u, v - u, v) else (v - u, u, v)) := by
        by_cases hle_uw : u ≤ v - u
        · simp [hle_uw, ble_iff.2 hle_uw]
        · have hfalse : Nat.ble u (v - u) = false := ble_eq_false.2 (not_le.1 hle_uw)
          simp [hle_uw, hfalse]
      rw [hpair_eq] at hpair_mem
      simpa [habc_eq] using hpair_mem

def eqNatList : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && eqNatList xs ys
  | _, _ => false

lemma eqNatList_sound : ∀ {xs ys : List ℕ}, eqNatList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [eqNatList, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, eqNatList_sound h.2]
  | [], _ :: _, h => by simp [eqNatList] at h
  | _ :: _, [], h => by simp [eqNatList] at h

def eqBuckets : List (ℕ × List ℕ) → List (ℕ × List ℕ) → Bool
  | [], [] => true
  | (r1, xs1) :: b1, (r2, xs2) :: b2 =>
    Nat.beq r1 r2 && eqNatList xs1 xs2 && eqBuckets b1 b2
  | _, _ => false

theorem eqBuckets_sound : ∀ {b1 b2 : List (ℕ × List ℕ)}, eqBuckets b1 b2 = true → b1 = b2
  | [], [], _ => rfl
  | (r1, xs1) :: b1, (r2, xs2) :: b2, h => by
    simp only [eqBuckets, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1.1, eqNatList_sound h.1.2, eqBuckets_sound h.2]
  | [], _ :: _, h => by simp [eqBuckets] at h
  | _ :: _, [], h => by simp [eqBuckets] at h

theorem runVerifyShards_complete {B C_max p_exp q_exp P_max fuel K : ℕ}
    {allowed : List (ℕ × ℕ × ℕ)} (hK : 0 < K)
    (hhdr : runVerifyHeader B C_max p_exp q_exp P_max fuel = true)
    (hshards : ∀ rem < K, runVerifyShard B C_max p_exp q_exp P_max fuel K rem allowed = true)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b) (hab : Nat.Coprime a b)
    (habc : a + b = c) (hc_max : c ≤ C_max)
    (hR : (radical (a * b * c)) ^ p_exp < c ^ q_exp) :
    (a, b, c) ∈ allowed :=
  runVerifyShardsOn_complete hK hhdr rfl hshards ha hb hle hab habc hc_max hR

theorem runVerify_complete {B C_max p_exp q_exp P_max fuel : ℕ}
    {allowed : List (ℕ × ℕ × ℕ)}
    (hver : runVerify B C_max p_exp q_exp P_max fuel allowed = true)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b) (hab : Nat.Coprime a b)
    (habc : a + b = c) (hc_max : c ≤ C_max)
    (hR : (radical (a * b * c)) ^ p_exp < c ^ q_exp) :
    (a, b, c) ∈ allowed := by
  unfold runVerify at hver
  rw [Bool.and_eq_true] at hver
  refine runVerifyShards_complete (K := 1) (by omega) hver.1 ?_ ha hb hle hab habc hc_max hR
  intro rem hrem
  have : rem = 0 := by omega
  subst this
  exact hver.2

/-! ### Part 5: Fast Bignum-Free Soundness Witnesses (`HitCert`) for Explicit Triples -/

def evalFact : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * evalFact rest

def radFact : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, _) :: rest => p * radFact rest

lemma evalFact_pos : ∀ (fs : List (ℕ × ℕ)),
    (∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2) → 0 < evalFact fs
  | [], _ => by simp [evalFact]
  | (p, e) :: rest, h => by
    have hp : p.Prime := (h (p, e) List.mem_cons_self).1
    have hrest : 0 < evalFact rest :=
      evalFact_pos rest fun pe hpe => h pe (List.mem_cons_of_mem _ hpe)
    unfold evalFact
    exact Nat.mul_pos (Nat.pow_pos hp.pos) hrest

lemma coprime_prime_evalFact {p : ℕ} (hp : p.Prime) :
    ∀ (fs : List (ℕ × ℕ)),
      (∀ pe ∈ fs, pe.1.Prime ∧ p < pe.1) → Nat.Coprime p (evalFact fs)
  | [], _ => by simp [evalFact]
  | (q, e) :: rest, h => by
    obtain ⟨hq, hpq⟩ := h (q, e) List.mem_cons_self
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
    have hcop_qe : Nat.Coprime p (q ^ e) := hcop_pq.pow_right e
    have hcop_rest : Nat.Coprime p (evalFact rest) :=
      coprime_prime_evalFact hp rest fun pe hpe => h pe (List.mem_cons_of_mem _ hpe)
    unfold evalFact
    exact hcop_qe.mul_right hcop_rest

theorem radical_evalFact : ∀ (fs : List (ℕ × ℕ)),
    List.Pairwise (· < ·) (fs.map Prod.fst) →
    (∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2) →
    radical (evalFact fs) = radFact fs
  | [], _, _ => by simp [evalFact, radFact]
  | (p, e) :: rest, hpw, hpe => by
    rw [List.map_cons, List.pairwise_cons] at hpw
    obtain ⟨hlt_rest, hpw_rest⟩ := hpw
    obtain ⟨hp, he_pos⟩ := hpe (p, e) List.mem_cons_self
    have hpe_rest : ∀ pe ∈ rest, pe.1.Prime ∧ 0 < pe.2 :=
      fun pe hm => hpe pe (List.mem_cons_of_mem _ hm)
    have hcop_p : Nat.Coprime p (evalFact rest) :=
      coprime_prime_evalFact hp rest fun pe hqf =>
        ⟨(hpe_rest pe hqf).1, hlt_rest pe.1 (List.mem_map.2 ⟨pe, hqf, rfl⟩)⟩
    have hcop_pe : Nat.Coprime (p ^ e) (evalFact rest) := hcop_p.pow_left e
    have hpos_rest : 0 < evalFact rest := evalFact_pos rest hpe_rest
    unfold evalFact radFact
    rw [radical_mul_of_coprime hcop_pe (pow_ne_zero e hp.ne_zero) hpos_rest.ne',
      radical_pow he_pos.ne', radical_prime hp, radical_evalFact rest hpw_rest hpe_rest]

/-- Elementary Bézout + prime-power factorization witness for a high-quality *abc* triple. -/
structure HitCert where
  triple : ℕ × ℕ × ℕ
  bez : ℕ × ℕ
  fact : List (ℕ × ℕ)

def checkHitCert (C_max p_exp q_exp : ℕ) (hc : HitCert) : Bool :=
  let a := hc.triple.1
  let b := hc.triple.2.1
  let c := hc.triple.2.2
  let x := hc.bez.1
  let y := hc.bez.2
  blt 0 a &&
  blt 0 b &&
  Nat.ble a b &&
  Nat.beq (a + b) c &&
  Nat.ble c C_max &&
  (Nat.beq (x * a + 1) (y * b) || Nat.beq (y * b + 1) (x * a)) &&
  isSortedLt (hc.fact.map Prod.fst) &&
  (hc.fact.all fun pe => checkPrime pe.1 && blt 0 pe.2) &&
  Nat.beq (evalFact hc.fact) (a * b * c) &&
  blt ((radFact hc.fact) ^ p_exp) (c ^ q_exp)

theorem checkHitCert_sound {C_max p_exp q_exp : ℕ} {hc : HitCert}
    (h : checkHitCert C_max p_exp q_exp hc = true) :
    0 < hc.triple.1 ∧ 0 < hc.triple.2.1 ∧ hc.triple.1 ≤ hc.triple.2.1 ∧
      Nat.Coprime hc.triple.1 hc.triple.2.1 ∧
      hc.triple.1 + hc.triple.2.1 = hc.triple.2.2 ∧
      hc.triple.2.2 ≤ C_max ∧
      (radical (hc.triple.1 * hc.triple.2.1 * hc.triple.2.2)) ^ p_exp <
        hc.triple.2.2 ^ q_exp := by
  unfold checkHitCert at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, blt_eq_true, Nat.ble_eq, Nat.beq_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hle⟩, habc⟩, hc_max⟩, hbez⟩, hsort⟩, hfact_p⟩, heval⟩, hpow⟩
  have hcop : Nat.Coprime hc.triple.1 hc.triple.2.1 := by
    rcases hbez with h1 | h2
    · have hd1 : Nat.gcd hc.triple.1 hc.triple.2.1 ∣ hc.bez.1 * hc.triple.1 + 1 := by
        rw [h1]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) hc.bez.2
      have hd0 : Nat.gcd hc.triple.1 hc.triple.2.1 ∣ hc.bez.1 * hc.triple.1 :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) hc.bez.1
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd0).1 hd1)
    · have hd1 : Nat.gcd hc.triple.1 hc.triple.2.1 ∣ hc.bez.2 * hc.triple.2.1 + 1 := by
        rw [h2]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) hc.bez.1
      have hd0 : Nat.gcd hc.triple.1 hc.triple.2.1 ∣ hc.bez.2 * hc.triple.2.1 :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) hc.bez.2
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd0).1 hd1)
  have hpw : List.Pairwise (· < ·) (hc.fact.map Prod.fst) :=
    isSortedLt_pairwise _ hsort
  have hpe : ∀ pe ∈ hc.fact, pe.1.Prime ∧ 0 < pe.2 := fun pe hm => by
    obtain ⟨hp1, hp2⟩ := hfact_p pe hm
    exact ⟨checkPrime_sound hp1, hp2⟩
  have hrad : radical (hc.triple.1 * hc.triple.2.1 * hc.triple.2.2) = radFact hc.fact := by
    rw [← heval]
    exact radical_evalFact hc.fact hpw hpe
  exact ⟨ha, hb, hle, hcop, habc, hc_max, hrad ▸ hpow⟩

end ABC.Quality
