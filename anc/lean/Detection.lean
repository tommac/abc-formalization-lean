import SUnitCore

/-! Detect a true equation using a single congruence. No order leaves are valid here. -/
namespace ABC.SUnit

def modulus : ℕ := 260454726805094570192182826121643919688597555706411641600000

def detect (M : ℕ) (S R : List ℕ) : ℕ → List Cn → Cert → Bool
  | 0, _, _ => false
  | _ + 1, cs, .leaf =>
      allEx cs &&
        let t := tripleOf S R (cs.map Cn.val)
        decide (t.1 + t.2.1 = t.2.2)
  | _ + 1, _, .order => false
  | _ + 1, cs, .refute m =>
      decide (m ∣ M) && modOK m S cs &&
        let a0 := prodRoleMod m S R (cs.map Cn.val) 0
        let b0 := prodRoleMod m S R (cs.map Cn.val) 1
        let c0 := prodRoleMod m S R (cs.map Cn.val) 2
        decide ((a0 + b0) % m ≠ c0 % m)
  | f + 1, cs, .peel i c0 c1 =>
      match cs[i]? with
      | some (.ar b s) =>
          detect M S R f (cs.set i (.ex b)) c0 && detect M S R f (cs.set i (.ar (b + s) s)) c1
      | _ => false
  | f + 1, cs, .split i d chs =>
      match cs[i]? with
      | some (.ar b s) =>
          decide (0 < d) && (List.range d).all fun r =>
            match chs[r]? with
            | some ch => detect M S R f (cs.set i (.ar (b + r * s) (d * s))) ch
            | none => false
      | _ => false

theorem detect_sound (M : ℕ) (S R : List ℕ) :
    ∀ (f : ℕ) (cs : List Cn) (cert : Cert) (es : List ℕ),
      detect M S R f cs cert = true → SatL cs es →
      (tripleOf S R es).1 + (tripleOf S R es).2.1 ≡ (tripleOf S R es).2.2 [MOD M] →
      (tripleOf S R es).1 + (tripleOf S R es).2.1 = (tripleOf S R es).2.2
  | 0, _, _, _, h, _, _ => by simp [detect] at h
  | _ + 1, cs, .leaf, es, h, hsat, _ => by
      simp only [detect, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [eq_vals_of_allEx h.1 hsat]
      exact h.2
  | _ + 1, _, .order, _, h, _, _ => by simp [detect] at h
  | _ + 1, cs, .refute m, es, h, hsat, heq => by
      simp only [detect, Bool.and_eq_true, decide_eq_true_eq, prodRoleMod_eq] at h
      obtain ⟨⟨hdvd, hmod⟩, hne⟩ := h
      exfalso
      apply hne
      have h0 := prodRole_modEq S R cs es 0 hmod hsat
      have h1 := prodRole_modEq S R cs es 1 hmod hsat
      have h2 := prodRole_modEq S R cs es 2 hmod hsat
      simp only [tripleOf] at heq
      rw [← Nat.add_mod, Nat.mod_mod]
      exact (h0.add h1).symm.trans ((heq.of_dvd hdvd).trans h2)
  | f + 1, cs, .peel i c0 c1, es, h, hsat, heq => by
      simp only [detect] at h
      cases hget : cs[i]? with
      | none => simp [hget] at h
      | some c =>
        cases c with
        | ex _ => simp [hget] at h
        | ar b s =>
          simp only [hget, Bool.and_eq_true] at h
          obtain ⟨x, hx, hsx⟩ := SatL_get hsat hget
          simp only [Cn.sat] at hsx
          obtain ⟨k, hk⟩ := hsx
          cases k with
          | zero =>
            refine detect_sound M S R f _ c0 es h.1 (SatL_set hsat hx ?_) heq
            simp only [Cn.sat]
            omega
          | succ k =>
            refine detect_sound M S R f _ c1 es h.2 (SatL_set hsat hx ?_) heq
            simp only [Cn.sat]
            exact ⟨k, by rw [hk]; ring⟩
  | f + 1, cs, .split i d chs, es, h, hsat, heq => by
      simp only [detect] at h
      cases hget : cs[i]? with
      | none => simp [hget] at h
      | some c =>
        cases c with
        | ex _ => simp [hget] at h
        | ar b s =>
          simp only [hget, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            List.mem_range] at h
          obtain ⟨hd, hall⟩ := h
          obtain ⟨x, hx, hsx⟩ := SatL_get hsat hget
          simp only [Cn.sat] at hsx
          obtain ⟨k, hk⟩ := hsx
          have hch := hall (k % d) (Nat.mod_lt _ hd)
          cases hc : chs[k % d]? with
          | none => simp [hc] at hch
          | some ch =>
            simp only [hc] at hch
            refine detect_sound M S R f _ ch es hch (SatL_set hsat hx ?_) heq
            simp only [Cn.sat]
            refine ⟨k / d, ?_⟩
            rw [hk]
            conv_lhs => rw [← Nat.mod_add_div k d]
            ring

end ABC.SUnit
