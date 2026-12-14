import QualityShard0
import QualityShard1
import QualityShard2
import QualityShard3
import QualityShard4
import QualityShard5
import QualityShard6
import QualityShard7

/-!
# Certified High-Quality *abc*-Hit Classifications via Radical-Pigeonhole Enumeration

Main kernel-checked theorems (zero `sorry`, zero `native_decide`, standard axioms only):

1. **`abc_quality_gt_7_5_le_100000_le_iff` / `abc_quality_gt_7_5_le_100000_iff`:**
   Across all coprime positive triples `a + b = c ≤ 100,000` (`2.5 × 10^9` canonical pairs before coprimality), there are
   **6** triples with `a ≤ b` (`12` ordered triples) satisfying `quality a b c > 7 / 5` (`1.4`):
   `(3, 125, 128)`, `(1, 2400, 2401)`, `(1, 4374, 4375)`, `(37, 32768, 32805)`,
   `(343, 59049, 59392)`, and `(7168, 78125, 85293)`.

2. **`abc_quality_gt_3_2_le_1000000_le_iff` / `abc_quality_gt_3_2_le_1000000_iff`:**
   Across all coprime positive triples `a + b = c ≤ 1,000,000` (`2.5 × 10^11` canonical pairs before coprimality), there are
   **2** triples with `a ≤ b` (`4` ordered triples) satisfying `quality a b c > 3 / 2` (`1.5`):
   `(1, 4374, 4375)` (`q ≈ 1.5679`) and `(343, 59049, 59392)` (`q ≈ 1.5471`).

3. **`abc_quality_gt_8_5_le_10000000_le_iff` / `abc_quality_gt_8_5_le_10000000_iff`
   (Uniqueness of Reyssat's Triple up to `10^7`):**
   Across all coprime positive triples `a + b = c ≤ 10,000,000` (`2.5 × 10^13` canonical pairs before coprimality),
   Éric Reyssat's triple `2 + 6,436,341 = 6,436,343` (`2 + 3^10 · 109 = 23^5`, `q ≈ 1.62991`) is
   the **unique** triple (`a ≤ b`) satisfying `quality a b c > 8 / 5` (`1.6`).
-/

namespace ABC.Quality

/-- Expand a canonical `a ≤ b` triple list (`a < b`) to all ordered triples `(a, b, c)` and
`(b, a, c)`. -/
def symmExpand (L : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  L ++ L.map fun t => (t.2.1, t.1, t.2.2)

/-! ### Kernel Checks of Headers, Pre-Materialized Bucket Tables, and Soundness Witnesses -/

theorem certs14_check :
    (Certs14_100k.all (checkHitCert 100000 7 5)) = true := by decide +kernel

theorem certs14_map : Certs14_100k.map HitCert.triple = Hits14_100k := rfl

theorem certs15_check :
    (Certs15_1M.all (checkHitCert 1000000 3 2)) = true := by decide +kernel

theorem certs15_map : Certs15_1M.map HitCert.triple = Hits15_1M := rfl

theorem certs16_check :
    (Certs16_10M.all (checkHitCert 10000000 8 5)) = true := by decide +kernel

theorem certs16_map : Certs16_10M.map HitCert.triple = Hits16_10M := rfl

theorem q14_hdr : runVerifyHeaderOn 240 100000 7 5 317 20 Primes240 Primes317 = true := by
  decide +kernel

theorem q14_buckets : eqBuckets (genBuckets 240 100000 20 Primes240) Buckets240 = true := by
  decide +kernel

theorem q15_hdr : runVerifyHeaderOn 464 1000000 3 2 1009 22 Primes464 Primes1009 = true := by
  decide +kernel

theorem q15_buckets : eqBuckets (genBuckets 464 1000000 22 Primes464) Buckets464 = true := by
  decide +kernel

theorem q16_hdr : runVerifyHeaderOn 825 10000000 8 5 3163 25 Primes825 Primes3163 = true := by
  decide +kernel

theorem q16_buckets : eqBuckets (genBuckets 825 10000000 25 Primes825) Buckets825 = true := by
  decide +kernel

private lemma sound_of_certs {C_max p_exp q_exp : ℕ} {certs : List HitCert}
    {hits : List (ℕ × ℕ × ℕ)}
    (hchk : (certs.all (checkHitCert C_max p_exp q_exp)) = true)
    (hmap : certs.map HitCert.triple = hits)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ hits) :
    0 < t.1 ∧ 0 < t.2.1 ∧ t.1 ≤ t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
      t.1 + t.2.1 = t.2.2 ∧ t.2.2 ≤ C_max ∧
      (radical (t.1 * t.2.1 * t.2.2)) ^ p_exp < t.2.2 ^ q_exp := by
  rw [← hmap, List.mem_map] at ht
  obtain ⟨hc, hmem, rfl⟩ := ht
  rw [List.all_eq_true] at hchk
  exact checkHitCert_sound (hchk hc hmem)

/-! ### Canonical (`a ≤ b`) Classification Theorems -/

theorem abc_quality_gt_7_5_le_100000_le_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧ c ≤ 100000 ∧
        quality a b c > (7 : ℝ) / 5) ↔
      (a, b, c) ∈ Hits14_100k := by
  constructor
  · rintro ⟨ha, hb, hle, hab, habc, hc_max, hqual⟩
    have hR : (radical (a * b * c)) ^ 7 < c ^ 5 :=
      (quality_gt_div_iff ha hb habc (p_exp := 7) (q_exp := 5) (by omega)).1
        (by norm_num at hqual ⊢; exact hqual)
    refine runVerifyShardsOn_complete (K := 8) (by omega) q14_hdr (eqBuckets_sound q14_buckets)
      ?_ ha hb hle hab habc hc_max hR
    intro rem hrem
    rcases rem with _ | _ | _ | _ | _ | _ | _ | _ | rem
    · exact q14_sh0
    · exact q14_sh1
    · exact q14_sh2
    · exact q14_sh3
    · exact q14_sh4
    · exact q14_sh5
    · exact q14_sh6
    · exact q14_sh7
    · omega
  · intro hmem
    obtain ⟨ha, hb, hle, hab, habc, hc_max, hR⟩ :=
      sound_of_certs certs14_check certs14_map hmem
    have hqual : quality a b c > (7 : ℝ) / (5 : ℝ) :=
      (quality_gt_div_iff ha hb habc (p_exp := 7) (q_exp := 5) (by omega)).2 hR
    exact ⟨ha, hb, hle, hab, habc, hc_max, by norm_num at hqual ⊢; exact hqual⟩

theorem abc_quality_gt_3_2_le_1000000_le_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧ c ≤ 1000000 ∧
        quality a b c > (3 : ℝ) / 2) ↔
      (a, b, c) ∈ Hits15_1M := by
  constructor
  · rintro ⟨ha, hb, hle, hab, habc, hc_max, hqual⟩
    have hR : (radical (a * b * c)) ^ 3 < c ^ 2 :=
      (quality_gt_div_iff ha hb habc (p_exp := 3) (q_exp := 2) (by omega)).1
        (by norm_num at hqual ⊢; exact hqual)
    refine runVerifyShardsOn_complete (K := 8) (by omega) q15_hdr (eqBuckets_sound q15_buckets)
      ?_ ha hb hle hab habc hc_max hR
    intro rem hrem
    rcases rem with _ | _ | _ | _ | _ | _ | _ | _ | rem
    · exact q15_sh0
    · exact q15_sh1
    · exact q15_sh2
    · exact q15_sh3
    · exact q15_sh4
    · exact q15_sh5
    · exact q15_sh6
    · exact q15_sh7
    · omega
  · intro hmem
    obtain ⟨ha, hb, hle, hab, habc, hc_max, hR⟩ :=
      sound_of_certs certs15_check certs15_map hmem
    have hqual : quality a b c > (3 : ℝ) / (2 : ℝ) :=
      (quality_gt_div_iff ha hb habc (p_exp := 3) (q_exp := 2) (by omega)).2 hR
    exact ⟨ha, hb, hle, hab, habc, hc_max, by norm_num at hqual ⊢; exact hqual⟩

/-- **Uniqueness of Reyssat's Triple (`2 + 6,436,341 = 6,436,343`, `a ≤ b`) up to `c ≤ 10^7`:**
Among all `2.5 × 10^13` pairs with `a + b = c ≤ 10,000,000` (`a ≤ b`), `(2, 6436341, 6436343)` is the
sole coprime triple with `quality a b c > 8 / 5` (`1.6`). -/
theorem abc_quality_gt_8_5_le_10000000_le_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧ c ≤ 10000000 ∧
        quality a b c > (8 : ℝ) / 5) ↔
      (a, b, c) = (2, 6436341, 6436343) := by
  have hiff : (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧ c ≤ 10000000 ∧
        quality a b c > (8 : ℝ) / 5) ↔
      (a, b, c) ∈ Hits16_10M := by
    constructor
    · rintro ⟨ha, hb, hle, hab, habc, hc_max, hqual⟩
      have hR : (radical (a * b * c)) ^ 8 < c ^ 5 :=
        (quality_gt_div_iff ha hb habc (p_exp := 8) (q_exp := 5) (by omega)).1
          (by norm_num at hqual ⊢; exact hqual)
      refine runVerifyShardsOn_complete (K := 8) (by omega) q16_hdr (eqBuckets_sound q16_buckets)
        ?_ ha hb hle hab habc hc_max hR
      intro rem hrem
      rcases rem with _ | _ | _ | _ | _ | _ | _ | _ | rem
      · exact q16_sh0
      · exact q16_sh1
      · exact q16_sh2
      · exact q16_sh3
      · exact q16_sh4
      · exact q16_sh5
      · exact q16_sh6
      · exact q16_sh7
      · omega
    · intro hmem
      obtain ⟨ha, hb, hle, hab, habc, hc_max, hR⟩ :=
        sound_of_certs certs16_check certs16_map hmem
      have hqual : quality a b c > (8 : ℝ) / (5 : ℝ) :=
        (quality_gt_div_iff ha hb habc (p_exp := 8) (q_exp := 5) (by omega)).2 hR
      exact ⟨ha, hb, hle, hab, habc, hc_max, by norm_num at hqual ⊢; exact hqual⟩
  simpa [Hits16_10M] using hiff

/-! ### Symmetric (`Wikipedia/ABC.lean`-style) Characterizations without `a ≤ b` -/

private lemma quality_symm (a b c : ℕ) : quality b a c = quality a b c := by
  unfold quality
  have heq : b * a * c = a * b * c := by ring
  rw [heq]

private lemma lift_symm_iff {C_max : ℕ} {θ : ℝ} {L : List (ℕ × ℕ × ℕ)}
    (hle_iff : ∀ a b c : ℕ,
      (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧ c ≤ C_max ∧ quality a b c > θ) ↔
        (a, b, c) ∈ L)
    (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ c ≤ C_max ∧ quality a b c > θ) ↔
      (a, b, c) ∈ symmExpand L := by
  constructor
  · rintro ⟨ha, hb, _, hpw, habc, hc_max, hqual⟩
    have hab : Nat.Coprime a b := (pairwise_coprime_iff_coprime ha hb habc).1 hpw
    unfold symmExpand
    rw [List.mem_append]
    rcases le_total a b with hle | hge
    · exact Or.inl ((hle_iff a b c).1 ⟨ha, hb, hle, hab, habc, hc_max, hqual⟩)
    · refine Or.inr (List.mem_map.2 ⟨(b, a, c), ?_, rfl⟩)
      exact (hle_iff b a c).1
        ⟨hb, ha, hge, hab.symm, by omega, hc_max, (quality_symm a b c).symm ▸ hqual⟩
  · intro hmem
    unfold symmExpand at hmem
    rw [List.mem_append, List.mem_map] at hmem
    rcases hmem with h_in | ⟨⟨x, y, z⟩, h_in, heq⟩
    · obtain ⟨ha, hb, _, hab, habc, hc_max, hqual⟩ := (hle_iff a b c).2 h_in
      exact ⟨ha, hb, by omega, (pairwise_coprime_iff_coprime ha hb habc).2 hab,
        habc, hc_max, hqual⟩
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨hx, hy, _, hxy, hxyz, hz_max, hqual⟩ := (hle_iff x y z).2 h_in
      have hyxz : y + x = z := by omega
      exact ⟨hy, hx, by omega, (pairwise_coprime_iff_coprime hy hx hyxz).2 hxy.symm,
        hyxz, hz_max, (quality_symm x y z) ▸ hqual⟩

theorem abc_quality_gt_7_5_le_100000_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ c ≤ 100000 ∧ quality a b c > (7 : ℝ) / 5) ↔
      (a, b, c) ∈ symmExpand Hits14_100k :=
  lift_symm_iff abc_quality_gt_7_5_le_100000_le_iff a b c

theorem abc_quality_gt_3_2_le_1000000_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ c ≤ 1000000 ∧ quality a b c > (3 : ℝ) / 2) ↔
      (a, b, c) ∈ symmExpand Hits15_1M :=
  lift_symm_iff abc_quality_gt_3_2_le_1000000_le_iff a b c

theorem abc_quality_gt_8_5_le_10000000_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ c ≤ 10000000 ∧ quality a b c > (8 : ℝ) / 5) ↔
      (a, b, c) = (2, 6436341, 6436343) ∨ (a, b, c) = (6436341, 2, 6436343) := by
  have hle_list : ∀ x y z : ℕ,
      (0 < x ∧ 0 < y ∧ x ≤ y ∧ Nat.Coprime x y ∧ x + y = z ∧ z ≤ 10000000 ∧
          quality x y z > (8 : ℝ) / 5) ↔
        (x, y, z) ∈ Hits16_10M := by
    intro x y z
    simpa [Hits16_10M] using abc_quality_gt_8_5_le_10000000_le_iff x y z
  simpa [symmExpand, Hits16_10M] using lift_symm_iff hle_list a b c

end ABC.Quality

#print axioms ABC.Quality.abc_quality_gt_7_5_le_100000_le_iff
#print axioms ABC.Quality.abc_quality_gt_7_5_le_100000_iff
#print axioms ABC.Quality.abc_quality_gt_3_2_le_1000000_le_iff
#print axioms ABC.Quality.abc_quality_gt_3_2_le_1000000_iff
#print axioms ABC.Quality.abc_quality_gt_8_5_le_10000000_le_iff
#print axioms ABC.Quality.abc_quality_gt_8_5_le_10000000_iff
