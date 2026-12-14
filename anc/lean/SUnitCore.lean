import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Nat

/-!
# A verified, bignum-free checker for exhaustive S-unit search

Fix a list `S` of primes. Every coprime positive triple `a + b = c` (`a ≤ b`) whose prime factors
lie in `S` is described by a *role* for each prime (it divides `a`, `b`, `c`, or none of them) and
an exponent. A certificate is a finite tree that splits the (infinite) exponent space into
arithmetic progressions and closes every branch by one of three elementary witnesses:

* `.leaf`: all exponents fixed; if `a ≤ b` and `a + b = c`, the triple is in `sols`.
* `.order`: capped lower bounds (`valCap`, capping `.ar` bases at `20`) and exactness of a side
  contradict `a ≤ b` or `a + b = c`.
* `.refute m`: binary modular exponentiation (`powMod`) verifies `p ^ (b + s) ≡ p ^ b [MOD m]`
  on every progression constraint, and `(A₀ + B₀) % m ≠ C₀ % m` at the base point.

Because `powMod` uses structural-fuel binary squaring modulo `m` and `valCap` caps non-exact
exponents at `20`, Lean's kernel reduces large certificates with `decide +kernel` without ever
constructing large integers or using `native_decide`. There is no bound on `c`.
-/

namespace ABC.SUnit

/-- A constraint on one exponent: exactly `e`, or in the progression `base + k * step`. -/
inductive Cn where
  | ex (e : ℕ)
  | ar (base step : ℕ)
  deriving DecidableEq, Repr

/-- Meaning of a constraint. -/
def Cn.sat : Cn → ℕ → Prop
  | .ex e, x => x = e
  | .ar b s, x => ∃ k, x = b + k * s

/-- Base exponent of a constraint. -/
def Cn.val : Cn → ℕ
  | .ex e => e
  | .ar b _ => b

/-- Capped lower-bound exponent (`min b 20` on progressions, exact `e` on `.ex`). -/
def Cn.valCap : Cn → ℕ
  | .ex e => e
  | .ar b _ => min b 20

/-- Pointwise satisfaction of a constraint list. -/
def SatL : List Cn → List ℕ → Prop
  | [], [] => True
  | c :: cs, e :: es => c.sat e ∧ SatL cs es
  | _, _ => False

/-- Product of `p ^ e` over the primes whose role is `r`. -/
def prodRole : List ℕ → List ℕ → List ℕ → ℕ → ℕ
  | p :: S, ro :: R, e :: E, r => (if ro = r then p ^ e else 1) * prodRole S R E r
  | _, _, _, _ => 1

/-- The triple `(a, b, c)` built from primes, roles and exponents. -/
def tripleOf (S R E : List ℕ) : ℕ × ℕ × ℕ :=
  (prodRole S R E 0, prodRole S R E 1, prodRole S R E 2)

/-! ### Structural-fuel binary modular exponentiation -/

/-- Binary modular exponentiation with structural fuel `k`; falls back to `(p ^ e) % m` at `0` so
`powModAux m k p e = (p ^ e) % m` holds unconditionally for all `m, k, p, e`. -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, p, e => (p ^ e) % m
  | k + 1, p, e =>
      if e = 0 then 1 % m
      else
        let half := powModAux m k ((p * p) % m) (e / 2)
        if e % 2 = 0 then half else (p * half) % m

/-- Fast kernel-reducible `(p ^ e) % m` (any fallback has exponent zero for `e < 2 ^ 64`). -/
def powMod (m p e : ℕ) : ℕ := powModAux m 64 p e

theorem powModAux_eq (m : ℕ) : ∀ (k p e : ℕ), powModAux m k p e = (p ^ e) % m
  | 0, _, _ => rfl
  | k + 1, p, e => by
      simp only [powModAux]
      split_ifs with he0 he2
      · subst he0
        simp
      · rw [powModAux_eq m k ((p * p) % m) (e / 2), ← Nat.pow_mod,
          show p * p = p ^ 2 from (sq p).symm, ← pow_mul, show 2 * (e / 2) = e by omega]
      · rw [powModAux_eq m k ((p * p) % m) (e / 2), ← Nat.pow_mod,
          show p * p = p ^ 2 from (sq p).symm, ← pow_mul]
        calc (p * (p ^ (2 * (e / 2)) % m)) % m
            = ((p % m) * ((p ^ (2 * (e / 2)) % m) % m)) % m := Nat.mul_mod _ _ _
          _ = ((p % m) * (p ^ (2 * (e / 2)) % m)) % m := by rw [Nat.mod_mod]
          _ = (p * p ^ (2 * (e / 2))) % m := (Nat.mul_mod _ _ _).symm
          _ = (p ^ (1 + 2 * (e / 2))) % m := by rw [pow_add, pow_one]
          _ = (p ^ e) % m := by rw [show 1 + 2 * (e / 2) = e by omega]

theorem powMod_eq (m p e : ℕ) : powMod m p e = (p ^ e) % m :=
  powModAux_eq m 64 p e

/-- Modular product `(prodRole S R E r) % m` computed without large intermediate powers. -/
def prodRoleMod (m : ℕ) : List ℕ → List ℕ → List ℕ → ℕ → ℕ
  | p :: S, ro :: R, e :: E, r =>
      ((if ro = r then powMod m p e else 1) * prodRoleMod m S R E r) % m
  | _, _, _, _ => 1 % m

theorem prodRoleMod_eq (m : ℕ) : ∀ (S R E : List ℕ) (r : ℕ),
    prodRoleMod m S R E r = (prodRole S R E r) % m
  | [], _, _, _ => by simp [prodRoleMod, prodRole]
  | _ :: _, [], _, _ => by simp [prodRoleMod, prodRole]
  | _ :: _, _ :: _, [], _ => by simp [prodRoleMod, prodRole]
  | p :: S, ro :: R, e :: E, r => by
      simp only [prodRoleMod, prodRole, prodRoleMod_eq m S R E r]
      split_ifs
      · rw [powMod_eq, ← Nat.mul_mod]
      · rw [one_mul, one_mul, Nat.mod_mod]

/-! ### Boolean certificate predicates -/

/-- All constraints are exact. -/
def allEx : List Cn → Bool
  | [] => true
  | .ex _ :: cs => allEx cs
  | .ar _ _ :: _ => false

/-- No progression constraint has role `r` (so side `r` is completely fixed). -/
def roleEx : List ℕ → List Cn → ℕ → Bool
  | ro :: R, .ar _ _ :: cs, r => decide (ro ≠ r) && roleEx R cs r
  | _ :: R, .ex _ :: cs, r => roleEx R cs r
  | _, _, _ => true

/-- Order contradiction from `valCap` lower bounds and `roleEx` exactness. -/
def orderOK (S R : List ℕ) (cs : List Cn) : Bool :=
  let t := tripleOf S R (cs.map Cn.valCap)
  (roleEx R cs 2 && decide (t.2.2 < t.1 + t.2.1)) ||
  (roleEx R cs 0 && roleEx R cs 1 && decide (t.1 + t.2.1 < t.2.2)) ||
  (roleEx R cs 1 && decide (t.2.1 < t.1))

/-- `p ^ (b + s) ≡ p ^ b [MOD m]` for every progression constraint. -/
def modOK (m : ℕ) : List ℕ → List Cn → Bool
  | p :: S, .ar b s :: cs => decide (powMod m p (b + s) = powMod m p b) && modOK m S cs
  | _ :: S, .ex _ :: cs => modOK m S cs
  | _, _ => true

/-- Certificate trees. -/
inductive Cert where
  | leaf
  | order
  | refute (m : ℕ)
  | peel (i : ℕ) (c0 c1 : Cert)
  | split (i d : ℕ) (chs : List Cert)

/-- The checker for ordered (`a ≤ b`) solutions. `f` is fuel (tree depth bound). -/
def check (S R : List ℕ) (sols : List (ℕ × ℕ × ℕ)) : ℕ → List Cn → Cert → Bool
  | 0, _, _ => false
  | _ + 1, cs, .leaf =>
      allEx cs &&
        let t := tripleOf S R (cs.map Cn.val)
        decide (t.1 ≤ t.2.1 → t.1 + t.2.1 = t.2.2 → t ∈ sols)
  | _ + 1, cs, .order => orderOK S R cs
  | _ + 1, cs, .refute m =>
      modOK m S cs &&
        let a0 := prodRoleMod m S R (cs.map Cn.val) 0
        let b0 := prodRoleMod m S R (cs.map Cn.val) 1
        let c0 := prodRoleMod m S R (cs.map Cn.val) 2
        decide ((a0 + b0) % m ≠ c0 % m)
  | f + 1, cs, .peel i c0 c1 =>
      match cs[i]? with
      | some (.ar b s) =>
          check S R sols f (cs.set i (.ex b)) c0 && check S R sols f (cs.set i (.ar (b + s) s)) c1
      | _ => false
  | f + 1, cs, .split i d chs =>
      match cs[i]? with
      | some (.ar b s) =>
          decide (0 < d) && (List.range d).all fun r =>
            match chs[r]? with
            | some ch => check S R sols f (cs.set i (.ar (b + r * s) (d * s))) ch
            | none => false
      | _ => false

/-! ### Soundness of the checker -/

theorem SatL_get : ∀ {cs : List Cn} {es : List ℕ} {i : ℕ} {c : Cn},
    SatL cs es → cs[i]? = some c → ∃ x, es[i]? = some x ∧ c.sat x
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by simp [SatL] at h
  | _ :: _, e :: _, 0, _, h, hc => by
      simp only [SatL] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ⟨e, rfl, h.1⟩
  | _ :: _, _ :: _, _ + 1, _, h, hc => by
      simp only [SatL] at h
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact SatL_get h.2 hc

theorem SatL_set : ∀ {cs : List Cn} {es : List ℕ} {i x : ℕ} {c : Cn},
    SatL cs es → es[i]? = some x → c.sat x → SatL (cs.set i c) es
  | [], [], _, _, _, _, hx, _ => by simp at hx
  | [], _ :: _, _, _, _, h, _, _ => by simp [SatL] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [SatL] at h
  | _ :: cs, _ :: es, 0, _, c, h, hx, hc => by
      simp only [SatL] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simp only [List.set_cons_zero, SatL]
      exact ⟨hc, h.2⟩
  | c' :: cs, e :: es, i + 1, x, c, h, hx, hc => by
      simp only [SatL] at h
      simp only [List.getElem?_cons_succ] at hx
      simp only [List.set_cons_succ, SatL]
      exact ⟨h.1, SatL_set h.2 hx hc⟩

theorem eq_vals_of_allEx : ∀ {cs : List Cn} {es : List ℕ},
    allEx cs = true → SatL cs es → es = cs.map Cn.val
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [SatL] at h
  | _ :: _, [], _, h => by simp [SatL] at h
  | .ex _ :: _, _ :: _, ha, h => by
      simp only [SatL, Cn.sat] at h
      simp only [allEx] at ha
      rw [eq_vals_of_allEx ha h.2, h.1]
      rfl
  | .ar _ _ :: _, _ :: _, ha, _ => by simp [allEx] at ha

theorem valCap_le_of_sat {c : Cn} {e : ℕ} (h : c.sat e) : c.valCap ≤ e := by
  cases c with
  | ex e' =>
    simp only [Cn.sat] at h
    simp [Cn.valCap, h]
  | ar b s =>
    simp only [Cn.sat] at h
    obtain ⟨k, rfl⟩ := h
    simp only [Cn.valCap]
    exact le_trans (Nat.min_le_left b 20) (Nat.le_add_right b (k * s))

theorem prodRole_valCap_le : ∀ (S R : List ℕ) (cs : List Cn) (es : List ℕ) (r : ℕ),
    (∀ p ∈ S, 0 < p) → SatL cs es →
    prodRole S R (cs.map Cn.valCap) r ≤ prodRole S R es r
  | [], _, _, _, _, _, _ => by simp [prodRole]
  | _ :: _, [], _, _, _, _, _ => by simp [prodRole]
  | _ :: _, _ :: _, [], [], _, _, _ => by simp [prodRole]
  | _ :: _, _ :: _, [], _ :: _, _, _, h => by simp [SatL] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [SatL] at h
  | p :: S, ro :: R, c :: cs, e :: es, r, hS, h => by
      simp only [SatL] at h
      have hp : 0 < p := hS p (List.mem_cons_self ..)
      have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (List.mem_cons_of_mem _ hq)
      have ih := prodRole_valCap_le S R cs es r hS' h.2
      simp only [List.map_cons, prodRole]
      split_ifs
      · exact Nat.mul_le_mul (Nat.pow_le_pow_right hp (valCap_le_of_sat h.1)) ih
      · exact Nat.mul_le_mul le_rfl ih

theorem prodRole_eq_valCap_of_roleEx : ∀ (S R : List ℕ) (cs : List Cn) (es : List ℕ) (r : ℕ),
    roleEx R cs r = true → SatL cs es →
    prodRole S R es r = prodRole S R (cs.map Cn.valCap) r
  | [], _, _, _, _, _, _ => by simp [prodRole]
  | _ :: _, [], _, _, _, _, _ => by simp [prodRole]
  | _ :: _, _ :: _, [], [], _, _, _ => by simp [prodRole]
  | _ :: _, _ :: _, [], _ :: _, _, _, h => by simp [SatL] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [SatL] at h
  | p :: S, ro :: R, c :: cs, e :: es, r, hrex, h => by
      simp only [SatL] at h
      cases c with
      | ex e' =>
        simp only [roleEx] at hrex
        simp only [Cn.sat] at h
        obtain ⟨he, hrest⟩ := h
        have ih := prodRole_eq_valCap_of_roleEx S R cs es r hrex hrest
        subst he
        simp [List.map_cons, prodRole, Cn.valCap, ih]
      | ar b s =>
        simp only [roleEx, Bool.and_eq_true, decide_eq_true_eq] at hrex
        have ih := prodRole_eq_valCap_of_roleEx S R cs es r hrex.2 h.2
        simp [List.map_cons, prodRole, hrex.1, ih]

theorem pow_modEq_of_step {p m b s : ℕ} (h : p ^ (b + s) ≡ p ^ b [MOD m]) :
    ∀ k, p ^ (b + k * s) ≡ p ^ b [MOD m]
  | 0 => by simp only [zero_mul, add_zero]; exact Nat.ModEq.refl _
  | k + 1 => by
      have hk := pow_modEq_of_step h k
      calc p ^ (b + (k + 1) * s) = p ^ (b + k * s) * p ^ s := by
            rw [← pow_add]; congr 1; ring
        _ ≡ p ^ b * p ^ s [MOD m] := hk.mul_right _
        _ = p ^ (b + s) := by rw [pow_add]
        _ ≡ p ^ b [MOD m] := h

theorem prodRole_modEq {m : ℕ} : ∀ (S R : List ℕ) (cs : List Cn) (es : List ℕ) (r : ℕ),
    modOK m S cs = true → SatL cs es →
    prodRole S R es r ≡ prodRole S R (cs.map Cn.val) r [MOD m]
  | [], _, _, _, _, _, _ => by simp only [prodRole]; exact Nat.ModEq.refl _
  | _ :: _, [], _, _, _, _, _ => by simp only [prodRole]; exact Nat.ModEq.refl _
  | _ :: _, _ :: _, [], [], _, _, _ => by
      simp only [List.map_nil, prodRole]; exact Nat.ModEq.refl _
  | _ :: _, _ :: _, [], _ :: _, _, _, h => by simp [SatL] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [SatL] at h
  | p :: S, ro :: R, c :: cs, e :: es, r, hm, h => by
      simp only [SatL] at h
      obtain ⟨hc, hrest⟩ := h
      have key : modOK m S cs = true ∧ p ^ e ≡ p ^ c.val [MOD m] := by
        cases c with
        | ex e' =>
          simp only [modOK] at hm
          simp only [Cn.sat] at hc
          subst hc
          exact ⟨hm, Nat.ModEq.refl _⟩
        | ar b s =>
          simp only [modOK, Bool.and_eq_true, decide_eq_true_eq, powMod_eq] at hm
          simp only [Cn.sat] at hc
          obtain ⟨k, rfl⟩ := hc
          exact ⟨hm.2, pow_modEq_of_step hm.1 k⟩
      have ih := prodRole_modEq S R cs es r key.1 hrest
      simp only [List.map_cons, prodRole]
      split_ifs
      · exact key.2.mul ih
      · exact (Nat.ModEq.refl 1).mul ih

/-- **Soundness**: if `check` accepts, every exponent vector in the branch with `a ≤ b` and
`a + b = c` gives a triple in `sols`. -/
theorem check_sound (S R : List ℕ) (sols : List (ℕ × ℕ × ℕ)) (hS : ∀ p ∈ S, 0 < p) :
    ∀ (f : ℕ) (cs : List Cn) (cert : Cert) (es : List ℕ),
      check S R sols f cs cert = true → SatL cs es →
      (tripleOf S R es).1 ≤ (tripleOf S R es).2.1 →
      (tripleOf S R es).1 + (tripleOf S R es).2.1 = (tripleOf S R es).2.2 →
      tripleOf S R es ∈ sols
  | 0, _, _, _, h, _, _, _ => by simp [check] at h
  | _ + 1, cs, .leaf, es, h, hsat, hle, heq => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hall, himp⟩ := h
      rw [eq_vals_of_allEx hall hsat] at hle heq ⊢
      exact himp hle heq
  | _ + 1, cs, .order, es, h, hsat, hle, heq => by
      exfalso
      simp only [check, orderOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have ha_ge := prodRole_valCap_le S R cs es 0 hS hsat
      have hb_ge := prodRole_valCap_le S R cs es 1 hS hsat
      have hc_ge := prodRole_valCap_le S R cs es 2 hS hsat
      simp only [tripleOf] at h hle heq
      rcases h with (⟨hc_ex, hlt⟩ | ⟨⟨ha_ex, hb_ex⟩, hlt⟩) | ⟨hb_ex, hlt⟩
      · have hc_eq := prodRole_eq_valCap_of_roleEx S R cs es 2 hc_ex hsat
        omega
      · have ha_eq := prodRole_eq_valCap_of_roleEx S R cs es 0 ha_ex hsat
        have hb_eq := prodRole_eq_valCap_of_roleEx S R cs es 1 hb_ex hsat
        omega
      · have hb_eq := prodRole_eq_valCap_of_roleEx S R cs es 1 hb_ex hsat
        omega
  | _ + 1, cs, .refute m, es, h, hsat, _, heq => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, prodRoleMod_eq] at h
      obtain ⟨hmod, hne⟩ := h
      exfalso
      apply hne
      have h0 := prodRole_modEq S R cs es 0 hmod hsat
      have h1 := prodRole_modEq S R cs es 1 hmod hsat
      have h2 := prodRole_modEq S R cs es 2 hmod hsat
      simp only [tripleOf] at heq
      have h3 : (prodRole S R (cs.map Cn.val) 0 + prodRole S R (cs.map Cn.val) 1) % m =
          (prodRole S R es 0 + prodRole S R es 1) % m := (h0.add h1).symm
      rw [← Nat.add_mod, h3, heq, Nat.mod_mod]
      exact h2
  | f + 1, cs, .peel i c0 c1, es, h, hsat, hle, heq => by
      simp only [check] at h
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
            refine check_sound S R sols hS f _ c0 es h.1 (SatL_set hsat hx ?_) hle heq
            simp only [Cn.sat]
            omega
          | succ k =>
            refine check_sound S R sols hS f _ c1 es h.2 (SatL_set hsat hx ?_) hle heq
            simp only [Cn.sat]
            exact ⟨k, by rw [hk]; ring⟩
  | f + 1, cs, .split i d chs, es, h, hsat, hle, heq => by
      simp only [check] at h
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
            refine check_sound S R sols hS f _ ch es hch (SatL_set hsat hx ?_) hle heq
            simp only [Cn.sat]
            refine ⟨k / d, ?_⟩
            rw [hk]
            conv_lhs => rw [← Nat.mod_add_div k d]
            ring

/-! ### Every admissible triple comes from a role vector -/

/-- Root constraint for a role: absent primes have exponent `0`, the others exponent `≥ 1`. -/
def rootCn (ro : ℕ) : Cn := if ro = 3 then .ex 0 else .ar 1 1

/-- Root constraint list for a role vector. -/
def rootCs (R : List ℕ) : List Cn := R.map rootCn

private theorem excl {p x y u v : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (h : Nat.Coprime (p ^ x * u) (p ^ y * v)) : False := by
  have hdvd : p ∣ Nat.gcd (p ^ x * u) (p ^ y * v) :=
    Nat.dvd_gcd (Dvd.dvd.mul_right (dvd_pow_self p hx.ne') u)
      (Dvd.dvd.mul_right (dvd_pow_self p hy.ne') v)
  rw [Nat.Coprime.gcd_eq_one h] at hdvd
  exact hp.not_dvd_one hdvd

theorem decomp : ∀ (S : List ℕ), (∀ p ∈ S, p.Prime) → ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    (∀ q, q.Prime → q ∣ a * b * c → q ∈ S) →
    ∃ R es : List ℕ, R.length = S.length ∧ (∀ x ∈ R, x < 4) ∧ SatL (rootCs R) es ∧
      prodRole S R es 0 = a ∧ prodRole S R es 1 = b ∧ prodRole S R es 2 = c
  | [], _, a, b, c, _, _, _, _, _, _, hq => by
      have h1 : a * b * c = 1 :=
        Nat.eq_one_iff_not_exists_prime_dvd.2 fun q hqp hqd => by simpa using hq q hqp hqd
      have hab : a * b = 1 := Nat.eq_one_of_mul_eq_one_right h1
      have hc1 : c = 1 := Nat.eq_one_of_mul_eq_one_left h1
      have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
      have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left hab
      subst ha1 hb1 hc1
      refine ⟨[], [], rfl, by simp, ?_, rfl, rfl, rfl⟩
      simp [rootCs, SatL]
  | p :: S, hS, a, b, c, ha, hb, hc, hab, hac, hbc, hq => by
      have hp : p.Prime := hS p (List.mem_cons_self ..)
      obtain ⟨α, a', hpa', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' p hp.one_lt.ne'
      obtain ⟨β, b', hpb', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.one_lt.ne'
      obtain ⟨γ, c', hpc', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc.ne' p hp.one_lt.ne'
      have ha' : 0 < a' := Nat.pos_of_ne_zero fun h => by simp [h] at ha
      have hb' : 0 < b' := Nat.pos_of_ne_zero fun h => by simp [h] at hb
      have hc' : 0 < c' := Nat.pos_of_ne_zero fun h => by simp [h] at hc
      have cop : ∀ {x y u v : ℕ}, Nat.Coprime (p ^ x * u) (p ^ y * v) → Nat.Coprime u v :=
        fun h => Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl)
          (Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) h)
      have hq' : ∀ q, q.Prime → q ∣ a' * b' * c' → q ∈ S := by
        intro q hqp hqd
        have hdiv : a' * b' * c' ∣ p ^ α * a' * (p ^ β * b') * (p ^ γ * c') :=
          mul_dvd_mul (mul_dvd_mul (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl))
            (Dvd.intro_left _ rfl)
        rcases List.mem_cons.1 (hq q hqp (dvd_trans hqd hdiv)) with rfl | hmem
        · exfalso
          rcases (Nat.Prime.dvd_mul hqp).1 hqd with h | h
          · rcases (Nat.Prime.dvd_mul hqp).1 h with h | h
            · exact hpa' h
            · exact hpb' h
          · exact hpc' h
        · exact hmem
      obtain ⟨R, es, hlen, hR4, hsat, h0, h1, h2⟩ :=
        decomp S (fun q hq => hS q (List.mem_cons_of_mem _ hq)) a' b' c' ha' hb' hc'
          (cop hab) (cop hac) (cop hbc) hq'
      simp only [rootCs] at hsat
      by_cases hα : 0 < α
      · have hβ : β = 0 := by
          by_contra hne; exact excl hp hα (Nat.pos_of_ne_zero hne) hab
        have hγ : γ = 0 := by
          by_contra hne; exact excl hp hα (Nat.pos_of_ne_zero hne) hac
        subst hβ hγ
        refine ⟨0 :: R, α :: es, by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · norm_num
          · exact hR4 x hx
        · simp only [rootCs, List.map_cons, SatL]
          refine ⟨?_, hsat⟩
          show ∃ k, α = 1 + k * 1
          exact ⟨α - 1, by omega⟩
        · simp [prodRole, h0]
        · simp [prodRole, h1]
        · simp [prodRole, h2]
      by_cases hβ : 0 < β
      · have hγ : γ = 0 := by
          by_contra hne; exact excl hp hβ (Nat.pos_of_ne_zero hne) hbc
        have hα0 : α = 0 := by omega
        subst hα0 hγ
        refine ⟨1 :: R, β :: es, by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · norm_num
          · exact hR4 x hx
        · simp only [rootCs, List.map_cons, SatL]
          refine ⟨?_, hsat⟩
          show ∃ k, β = 1 + k * 1
          exact ⟨β - 1, by omega⟩
        · simp [prodRole, h0]
        · simp [prodRole, h1]
        · simp [prodRole, h2]
      by_cases hγ : 0 < γ
      · have hα0 : α = 0 := by omega
        have hβ0 : β = 0 := by omega
        subst hα0 hβ0
        refine ⟨2 :: R, γ :: es, by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · norm_num
          · exact hR4 x hx
        · simp only [rootCs, List.map_cons, SatL]
          refine ⟨?_, hsat⟩
          show ∃ k, γ = 1 + k * 1
          exact ⟨γ - 1, by omega⟩
        · simp [prodRole, h0]
        · simp [prodRole, h1]
        · simp [prodRole, h2]
      have hα0 : α = 0 := by omega
      have hβ0 : β = 0 := by omega
      have hγ0 : γ = 0 := by omega
      subst hα0 hβ0 hγ0
      refine ⟨3 :: R, 0 :: es, by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · norm_num
        · exact hR4 x hx
      · simp only [rootCs, List.map_cons, SatL]
        refine ⟨?_, hsat⟩
        show (0 : ℕ) = 0
        rfl
      · simp [prodRole, h0]
      · simp [prodRole, h1]
      · simp [prodRole, h2]

/-- Look up the certificate for a role vector. -/
def certOf (table : List (List ℕ × Cert)) (R : List ℕ) : Cert := (table.lookup R).getD .leaf

/-- **Completeness (`a ≤ b`)**: if every role vector passes `check` (under any certificate map
`getCert`), then `sols` contains every coprime positive triple `a + b = c` (`a ≤ b`) whose
prime factors all lie in `S`. -/
theorem complete_le_of_check (S : List ℕ) (sols : List (ℕ × ℕ × ℕ))
    (getCert : List ℕ → Cert) (F : ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hcheck : ∀ R : List ℕ, R.length = S.length → (∀ x ∈ R, x < 4) →
      check S R sols F (rootCs R) (getCert R) = true)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b) (hab : Nat.Coprime a b)
    (habc : a + b = c) (hq : ∀ q, q.Prime → q ∣ a * b * c → q ∈ S) : (a, b, c) ∈ sols := by
  have hc : 0 < c := by omega
  have hac : Nat.Coprime a c := by rw [← habc]; exact Nat.coprime_self_add_right.2 hab
  have hbc : Nat.Coprime b c := by rw [← habc]; exact Nat.coprime_add_self_right.2 hab.symm
  obtain ⟨R, es, hlen, hR4, hsat, h0, h1, h2⟩ := decomp S hS a b c ha hb hc hab hac hbc hq
  have hmem := check_sound S R sols (fun p hp => (hS p hp).pos) F (rootCs R) (getCert R) es
    (hcheck R hlen hR4) hsat (by simp only [tripleOf, h0, h1]; exact hle)
    (by simp only [tripleOf, h0, h1, h2]; exact habc)
  simpa only [tripleOf, h0, h1, h2] using hmem

end ABC.SUnit
