import Mathlib.NumberTheory.PrimesCongruentOne
import DetectionShard0
import DetectionShard1
import DetectionShard2
import DetectionShard3
import Transfer
import SUnitCertificates

namespace ABC.SUnit

def detector : List ℕ → Cert
  | [0,y,z,w] => tree0 y z w
  | [1,y,z,w] => tree1 y z w
  | [2,y,z,w] => tree2 y z w
  | [3,y,z,w] => tree3 y z w
  | _ => .leaf

theorem validated : ∀ x < 4, ∀ y < 4, ∀ z < 4, ∀ w < 4,
    detect modulus [2,3,5,7] [x,y,z,w] 62 (rootCs [x,y,z,w])
      (detector [x,y,z,w]) = true := by
  intro x hx y hy z hz w hw
  rcases x with _ | _ | _ | _ | x
  · exact detect_0 y hy z hz w hw
  · exact detect_1 y hy z hz w hw
  · exact detect_2 y hy z hz w hw
  · exact detect_3 y hy z hz w hw
  · omega

theorem detects2357 : Detects {2, 3, 5, 7} modulus := by
  intro a b c ha hb hc hab hac hbc hs hm
  have hS : ∀ p ∈ ([2,3,5,7] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_three, Nat.prime_five, by decide]
  obtain ⟨R, es, hlen, h4, hsat, h0, h1, h2⟩ :=
    decomp _ hS a b c ha hb hc hab hac hbc (fun p hp hd => by simpa using hs p hp hd)
  have chk : detect modulus [2,3,5,7] R 62 (rootCs R) (detector R) = true := by
    rcases R with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨u, R⟩⟩⟩⟩⟩
    all_goals try simp at hlen
    exact validated x (h4 x (by simp)) y (h4 y (by simp)) z (h4 z (by simp)) w (h4 w (by simp))
  have key := detect_sound _ _ _ _ _ _ _ chk hsat (by simpa only [tripleOf,h0,h1,h2] using hm)
  simpa only [tripleOf,h0,h1,h2] using key

theorem extended2357_iff (T : Set ℕ)
    (hM : ∀ p ∈ T, p ≡ 1 [MOD modulus])
    (hchain : ∀ q ∈ T, ∀ p ∈ T, q < p → p ≡ 1 [MOD q])
    (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
      Supported ({2,3,5,7} ∪ T) (a*b*c)) ↔ (a,b,c) ∈ S2357Sols := by
  rw [← S2357_iff]
  constructor
  · rintro ⟨ha,hb,hab,he,hs⟩
    refine ⟨ha,hb,hab,he,?_⟩
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    simpa using transfer detects2357 hM hchain ha hb hab he hs p hpp hd
  · rintro ⟨ha,hb,hab,he,hs⟩
    refine ⟨ha,hb,hab,he,?_⟩
    intro p hp hd
    left
    have hn : a*b*c ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
    simpa using hs (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)

/-- Build a chain above any prescribed bound. Each step enforces all earlier
residues at once by taking a multiple of the preceding term's factorial. -/
theorem infinite_chain {M : ℕ} (hM : M ≠ 0) (B : ℕ) :
    ∃ T : Set ℕ, T.Infinite ∧ (∀ p ∈ T, p.Prime ∧ B < p) ∧
      (∀ p ∈ T, p ≡ 1 [MOD M]) ∧
      (∀ q ∈ T, ∀ p ∈ T, q < p → p ≡ 1 [MOD q]) := by
  have step : ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≡ 1 [MOD M * n.factorial] :=
    fun n => Nat.exists_prime_gt_modEq_one n (mul_ne_zero hM (Nat.factorial_ne_zero n))
  choose f hf using step
  let g : ℕ → ℕ := Nat.rec B (fun _ n => f n)
  have inc : StrictMono g := strictMono_nat_of_lt_succ (fun n => (hf (g n)).2.1)
  have mono : StrictMono (fun i => g (i+1)) := fun _ _ h => inc (Nat.succ_lt_succ h)
  refine ⟨Set.range (fun i => g (i+1)), Set.infinite_range_of_injective mono.injective, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(hf (g i)).1, inc (Nat.succ_pos i)⟩
  · rintro _ ⟨i, rfl⟩
    exact Nat.ModEq.of_dvd (Nat.dvd_mul_right M _) (hf (g i)).2.2
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have hij : i+1 ≤ j := mono.lt_iff_lt.mp h
    have hd : g (i+1) ∣ (g j).factorial :=
      Nat.dvd_factorial (hf (g i)).1.pos (inc.monotone hij)
    exact Nat.ModEq.of_dvd (dvd_mul_of_dvd_right hd M) (hf (g j)).2.2

/-- The infinite extension exists above any prescribed cutoff and has
exactly the original ordered solution list, without a height bound. -/
theorem exists_infinite2357 (B : ℕ) :
    ∃ T : Set ℕ, T.Infinite ∧ (∀ p ∈ T, p.Prime ∧ max B 7 < p) ∧
      ∀ a b c : ℕ, (0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
        Supported ({2,3,5,7} ∪ T) (a*b*c)) ↔ (a,b,c) ∈ S2357Sols := by
  obtain ⟨T, hinf, hp, hm, hc⟩ := infinite_chain (M := modulus) (by decide) (max B 7)
  exact ⟨T, hinf, hp, extended2357_iff T hm hc⟩

end ABC.SUnit
