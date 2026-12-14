import Detection

/-! Transfer a congruence test to a possibly infinite set of allowed primes. -/
namespace ABC.SUnit

def Supported (S : Set ℕ) (n : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ n → p ∈ S

def Detects (S : Set ℕ) (M : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    Supported S (a * b * c) → a + b ≡ c [MOD M] → a + b = c

/-- Delete factors outside S, preserving the residue at M and at a second
modulus q whenever q does not divide the original integer. -/
theorem stripOutside {S : Set ℕ} {M q n : ℕ} (hn : 0 < n)
    (h : ∀ p, Nat.Prime p → p ∣ n → p ∉ S →
        p ≡ 1 [MOD M] ∧ (p ≠ q → p ≡ 1 [MOD q])) :
    ∃ d : ℕ, d ∣ n ∧ Supported S d ∧ n ≡ d [MOD M] ∧ (¬q ∣ n → n ≡ d [MOD q]) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Supported S n
    · exact ⟨n, dvd_refl n, hs, Nat.ModEq.rfl, fun _ => Nat.ModEq.rfl⟩
    unfold Supported at hs
    push Not at hs
    obtain ⟨p, hp, hpn, hout⟩ := hs
    obtain ⟨hm, hq⟩ := h p hp hpn hout
    obtain ⟨k, hk⟩ := hpn
    have hd : k ∣ n := hk.symm ▸ Nat.dvd_mul_left k p
    have hpos := Nat.pos_of_dvd_of_pos hd hn
    have hlt : k < n := by
      calc k = 1 * k := by simp
           _ < p * k := Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
           _ = n := hk.symm
    obtain ⟨d, hdvd, hsupp, hdM, hdq⟩ :=
      ih k hlt hpos (fun r hr hrk => h r hr (dvd_trans hrk hd))
    refine ⟨d, dvd_trans hdvd hd, hsupp, ?_, ?_⟩
    · rw [hk]
      simpa only [one_mul] using hm.mul hdM
    · intro hqn
      have hpq : p ≠ q := by
        rintro rfl
        exact hqn (hk.symm ▸ Nat.dvd_mul_right p k)
      rw [hk]
      simpa only [one_mul] using (hq hpq).mul (hdq (fun hqk => hqn (dvd_trans hqk hd)))

private theorem exclude {p a b : ℕ} (hp : Nat.Prime p) (hab : a.Coprime b) (ha : p ∣ a) :
    ¬ p ∣ b := fun hb => hp.not_dvd_one (hab ▸ Nat.dvd_gcd ha hb : p ∣ 1)

/-- If outside primes are 1 modulo M and each larger one is 1 modulo each
smaller one, no outside prime can occur. No finiteness hypothesis on T. -/
theorem transfer {S T : Set ℕ} {M : ℕ} (test : Detects S M)
    (hM : ∀ p ∈ T, p ≡ 1 [MOD M])
    (hchain : ∀ q ∈ T, ∀ p ∈ T, q < p → p ≡ 1 [MOD q])
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (he : a + b = c)
    (h : Supported (S ∪ T) (a * b * c)) : Supported S (a * b * c) := by
  classical
  by_contra hn
  unfold Supported at hn
  push Not at hn
  let q := Nat.find hn
  have qs : q.Prime ∧ q ∣ a*b*c ∧ q ∉ S := Nat.find_spec hn
  obtain ⟨hq, hqd, hqs⟩ := qs
  have hqt := (h q hq hqd).resolve_left hqs
  have aux : ∀ n : ℕ, n ∣ a*b*c → ∀ p, Nat.Prime p → p ∣ n → p ∉ S →
      p ≡ 1 [MOD M] ∧ (p ≠ q → p ≡ 1 [MOD q]) := by
    intro n hd p hp hpn hps
    have hpd := dvd_trans hpn hd
    have hpt := (h p hp hpd).resolve_left hps
    have hle : q ≤ p := Nat.find_min' hn ⟨hp, hpd, hps⟩
    exact ⟨hM p hpt, fun hne => hchain q hqt p hpt (lt_of_le_of_ne hle hne.symm)⟩
  have hc : 0 < c := by omega
  have hac : a.Coprime c := by rw [← he]; exact Nat.coprime_self_add_right.2 hab
  have hbc : b.Coprime c := by rw [← he]; exact Nat.coprime_add_self_right.2 hab.symm
  obtain ⟨x, dx, sx, mx, qx⟩ := stripOutside ha (aux a (dvd_mul_of_dvd_left (Nat.dvd_mul_right a b) c))
  obtain ⟨y, dy, sy, my, qy⟩ := stripOutside hb (aux b (dvd_mul_of_dvd_left (Nat.dvd_mul_left b a) c))
  obtain ⟨z, dz, sz, mz, qz⟩ := stripOutside hc (aux c (Nat.dvd_mul_left c (a*b)))
  have hs : Supported S (x * y * z) := by
    intro p hp hdiv
    rw [hp.dvd_mul, hp.dvd_mul] at hdiv
    rcases hdiv with (hx | hy) | hz
    · exact sx p hp hx
    · exact sy p hp hy
    · exact sz p hp hz
  have eq := test x y z (Nat.pos_of_dvd_of_pos dx ha) (Nat.pos_of_dvd_of_pos dy hb)
    (Nat.pos_of_dvd_of_pos dz hc)
    ((hab.coprime_dvd_left dx).coprime_dvd_right dy)
    ((hac.coprime_dvd_left dx).coprime_dvd_right dz)
    ((hbc.coprime_dvd_left dy).coprime_dvd_right dz) hs
    ((mx.add my).symm.trans (by rw [he]; exact mz))
  have bridge : a + b ≡ x + y [MOD q] ↔ c ≡ z [MOD q] := by rw [he,eq]
  rw [hq.dvd_mul,hq.dvd_mul] at hqd
  rcases hqd with (qa | qb) | qc
  · have ax := (qy (exclude hq hab qa)).add_right_cancel (bridge.mpr (qz (exclude hq hac qa)))
    exact hqs (sx q hq (Nat.modEq_zero_iff_dvd.mp (ax.symm.trans qa.modEq_zero_nat)))
  · have by' := (qx (exclude hq hab.symm qb)).add_left_cancel (bridge.mpr (qz (exclude hq hbc qb)))
    exact hqs (sy q hq (Nat.modEq_zero_iff_dvd.mp (by'.symm.trans qb.modEq_zero_nat)))
  · have cz := bridge.mp ((qx (exclude hq hac.symm qc)).add (qy (exclude hq hbc.symm qc)))
    exact hqs (sz q hq (Nat.modEq_zero_iff_dvd.mp (cz.symm.trans qc.modEq_zero_nat)))

end ABC.SUnit
