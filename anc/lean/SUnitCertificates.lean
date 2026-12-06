import SUnitData
import SUnit2357Shard0
import SUnit2357Shard1
import SUnit2357Shard2
import SUnit2357Shard3
import EquivalencesAndConsequences

/-!
# Complete Classification of `{2, 3}`, `{2, 3, 5}`, and `{2, 3, 5, 7}` *abc* Triples (Unbounded `c`)

Main results (no `sorry`, no `native_decide`; all certificates checked by Lean's kernel):

* `S23_le_iff`, `S235_le_iff`, `S2357_le_iff` (and symmetric forms `S23_iff`, `S235_iff`,
  `S2357_iff`): a triple `(a, b, c)` (`a ≤ b`) is a coprime positive solution of `a + b = c`
  with every prime factor of `abc` in `S` **iff** it belongs to the explicit generated list:
  - `4` solutions (`7` ordered) for `S = {2, 3}`,
  - `17` solutions (`33` ordered) for `S = {2, 3, 5}`,
  - `63` solutions (`125` ordered) for `S = {2, 3, 5, 7}`.
* `abc_hits_23`, `abc_hits_235`, `abc_hits_2357`: the *abc*-hits (`rad(abc) < c`, `a ≤ b`)
  with prime support in `S` are completely classified over all of `ℕ`:
  - `1` hit (`1 + 8 = 9`) for `{2, 3}`,
  - `4` hits (up to `3 + 125 = 128`, quality `≈ 1.4266`) for `{2, 3, 5}`,
  - `17` hits (up to `1 + 2400 = 2401` and `1 + 4374 = 4375`, quality `≈ 1.5679`) for `{2, 3, 5, 7}`.

The proof is completely elementary, relying solely on modular congruences and order bounds
(`SUnitCore`), without Baker's linear forms in logarithms or modularity.
-/

namespace ABC.SUnit

/-- Expand an `a ≤ b` solution list to all ordered pairs `(a, b, c)` and `(b, a, c)`. -/
def symmExpand (L : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  L ++ (L.filter fun t => decide (t.1 < t.2.1)).map fun t => (t.2.1, t.1, t.2.2)

def S23Sols : List (ℕ × ℕ × ℕ) := symmExpand S23SolsLE
def S235Sols : List (ℕ × ℕ × ℕ) := symmExpand S235SolsLE
def S2357Sols : List (ℕ × ℕ × ℕ) := symmExpand S2357SolsLE

/-! ### Kernel checks of `{2, 3}` and `{2, 3, 5}` certificates (`{2, 3, 5, 7}` is in the 4 shards) -/

theorem S23_check : ∀ x < 4, ∀ y < 4,
    check [2, 3] [x, y] S23SolsLE 12 (rootCs [x, y]) (certOf S23Table [x, y]) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem S235_check : ∀ x < 4, ∀ y < 4, ∀ z < 4,
    check [2, 3, 5] [x, y, z] S235SolsLE 32 (rootCs [x, y, z]) (certOf S235Table [x, y, z]) =
      true := by
  decide +kernel

/-- Dispatch across the 4 parallel `{2, 3, 5, 7}` certificate shards. -/
def cert2357 : List ℕ → Cert
  | [0, y, z, w] => cert2357_0 y z w
  | [1, y, z, w] => cert2357_1 y z w
  | [2, y, z, w] => cert2357_2 y z w
  | [3, y, z, w] => cert2357_3 y z w
  | _ => .leaf

theorem S2357_check : ∀ x < 4, ∀ y < 4, ∀ z < 4, ∀ w < 4,
    check [2, 3, 5, 7] [x, y, z, w] S2357SolsLE 55 (rootCs [x, y, z, w])
      (cert2357 [x, y, z, w]) = true := by
  intro x hx y hy z hz w hw
  rcases x with _ | _ | _ | _ | x
  · exact S2357_check_0 y hy z hz w hw
  · exact S2357_check_1 y hy z hz w hw
  · exact S2357_check_2 y hy z hz w hw
  · exact S2357_check_3 y hy z hz w hw
  · omega

/-! ### Soundness of the explicit solution lists -/

theorem S23_le_sound : ∀ t ∈ S23SolsLE, 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 ≤ t.2.1 ∧
    Nat.Coprime t.1 t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ (t.1 * t.2.1 * t.2.2).primeFactors ⊆ {2, 3} := by
  decide +kernel

theorem S235_le_sound : ∀ t ∈ S235SolsLE, 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 ≤ t.2.1 ∧
    Nat.Coprime t.1 t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
    (t.1 * t.2.1 * t.2.2).primeFactors ⊆ {2, 3, 5} := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem S2357_le_sound : ∀ t ∈ S2357SolsLE, 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 ≤ t.2.1 ∧
    Nat.Coprime t.1 t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
    (t.1 * t.2.1 * t.2.2).primeFactors ⊆ {2, 3, 5, 7} := by
  decide +kernel

/-! ### Completeness for `a ≤ b` -/

theorem S23_le_complete {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b)
    (hab : Nat.Coprime a b) (habc : a + b = c) (hS : (a * b * c).primeFactors ⊆ {2, 3}) :
    (a, b, c) ∈ S23SolsLE := by
  refine complete_le_of_check [2, 3] S23SolsLE (certOf S23Table) 12 ?_ ?_ ha hb hle hab habc ?_
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [Nat.prime_two, Nat.prime_three]
  · intro R hlen h4
    rcases R with _ | ⟨x, _ | ⟨y, _ | ⟨z, R⟩⟩⟩
    all_goals try simp at hlen
    exact S23_check x (h4 x (by simp)) y (h4 y (by simp))
  · intro q hq hqd
    have hne : a * b * c ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
    have hmem := hS (Nat.mem_primeFactors.2 ⟨hq, hqd, hne⟩)
    simpa using hmem

theorem S235_le_complete {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b)
    (hab : Nat.Coprime a b) (habc : a + b = c) (hS : (a * b * c).primeFactors ⊆ {2, 3, 5}) :
    (a, b, c) ∈ S235SolsLE := by
  refine complete_le_of_check [2, 3, 5] S235SolsLE (certOf S235Table) 32 ?_ ?_ ha hb hle hab habc ?_
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_three, Nat.prime_five]
  · intro R hlen h4
    rcases R with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, R⟩⟩⟩⟩
    all_goals try simp at hlen
    exact S235_check x (h4 x (by simp)) y (h4 y (by simp)) z (h4 z (by simp))
  · intro q hq hqd
    have hne : a * b * c ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
    have hmem := hS (Nat.mem_primeFactors.2 ⟨hq, hqd, hne⟩)
    simpa using hmem

theorem S2357_le_complete {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a ≤ b)
    (hab : Nat.Coprime a b) (habc : a + b = c) (hS : (a * b * c).primeFactors ⊆ {2, 3, 5, 7}) :
    (a, b, c) ∈ S2357SolsLE := by
  refine complete_le_of_check [2, 3, 5, 7] S2357SolsLE cert2357 55 ?_ ?_ ha hb hle hab habc ?_
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_three, Nat.prime_five, by decide]
  · intro R hlen h4
    rcases R with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨u, R⟩⟩⟩⟩⟩
    all_goals try simp at hlen
    exact S2357_check x (h4 x (by simp)) y (h4 y (by simp)) z (h4 z (by simp)) w (h4 w (by simp))
  · intro q hq hqd
    have hne : a * b * c ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
    have hmem := hS (Nat.mem_primeFactors.2 ⟨hq, hqd, hne⟩)
    simpa using hmem

/-! ### Full `iff` characterizations (both `a ≤ b` and unrestricted `(a, b, c)`) -/

theorem S23_le_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧
        (a * b * c).primeFactors ⊆ {2, 3}) ↔
      (a, b, c) ∈ S23SolsLE :=
  ⟨fun ⟨ha, hb, hle, hab, habc, hS⟩ => S23_le_complete ha hb hle hab habc hS,
   fun h => S23_le_sound _ h⟩

theorem S235_le_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧
        (a * b * c).primeFactors ⊆ {2, 3, 5}) ↔
      (a, b, c) ∈ S235SolsLE :=
  ⟨fun ⟨ha, hb, hle, hab, habc, hS⟩ => S235_le_complete ha hb hle hab habc hS,
   fun h => S235_le_sound _ h⟩

theorem S2357_le_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧
        (a * b * c).primeFactors ⊆ {2, 3, 5, 7}) ↔
      (a, b, c) ∈ S2357SolsLE :=
  ⟨fun ⟨ha, hb, hle, hab, habc, hS⟩ => S2357_le_complete ha hb hle hab habc hS,
   fun h => S2357_le_sound _ h⟩

private lemma mem_symmExpand_iff {L : List (ℕ × ℕ × ℕ)}
    (hL : ∀ t ∈ L, t.1 ≤ t.2.1) {a b c : ℕ} :
    (a, b, c) ∈ symmExpand L ↔ (a ≤ b ∧ (a, b, c) ∈ L) ∨ (b < a ∧ (b, a, c) ∈ L) := by
  simp only [symmExpand, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨⟨x, y, z⟩, ⟨hmem, hlt⟩, heq⟩)
    · exact Or.inl ⟨hL _ h, h⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact Or.inr ⟨hlt, hmem⟩
  · rintro (⟨_, h⟩ | ⟨hlt, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(b, a, c), ⟨h, hlt⟩, rfl⟩

/-- All ordered coprime positive solutions of `a + b = c` with prime support in `{2, 3}` (`7` total). -/
theorem S23_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧ (a * b * c).primeFactors ⊆ {2, 3}) ↔
      (a, b, c) ∈ S23Sols := by
  rw [S23Sols, mem_symmExpand_iff (fun t ht => (S23_le_sound t ht).2.2.1)]
  rcases le_or_gt a b with hle | hlt
  · constructor
    · rintro ⟨ha, hb, hab, habc, hS⟩
      exact Or.inl ⟨hle, S23_le_complete ha hb hle hab habc hS⟩
    · rintro (⟨_, h⟩ | ⟨hlt', _⟩)
      · obtain ⟨ha, hb, _, hab, habc, hS⟩ := S23_le_sound _ h
        exact ⟨ha, hb, hab, habc, hS⟩
      · omega
  · have hmul : b * a * c = a * b * c := by ring
    constructor
    · rintro ⟨ha, hb, hab, habc, hS⟩
      refine Or.inr ⟨hlt, S23_le_complete hb ha hlt.le hab.symm (by omega) ?_⟩
      rwa [hmul]
    · rintro (⟨hle', _⟩ | ⟨_, h⟩)
      · omega
      · obtain ⟨hb, ha, _, hab, habc, hS⟩ := S23_le_sound _ h
        dsimp only at hb ha hab habc hS
        rw [hmul] at hS
        exact ⟨ha, hb, hab.symm, by omega, hS⟩

/-- All ordered coprime positive solutions of `a + b = c` with prime support in `{2, 3, 5}` (`33` total). -/
theorem S235_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧ (a * b * c).primeFactors ⊆ {2, 3, 5}) ↔
      (a, b, c) ∈ S235Sols := by
  rw [S235Sols, mem_symmExpand_iff (fun t ht => (S235_le_sound t ht).2.2.1)]
  rcases le_or_gt a b with hle | hlt
  · constructor
    · rintro ⟨ha, hb, hab, habc, hS⟩
      exact Or.inl ⟨hle, S235_le_complete ha hb hle hab habc hS⟩
    · rintro (⟨_, h⟩ | ⟨hlt', _⟩)
      · obtain ⟨ha, hb, _, hab, habc, hS⟩ := S235_le_sound _ h
        exact ⟨ha, hb, hab, habc, hS⟩
      · omega
  · have hmul : b * a * c = a * b * c := by ring
    constructor
    · rintro ⟨ha, hb, hab, habc, hS⟩
      refine Or.inr ⟨hlt, S235_le_complete hb ha hlt.le hab.symm (by omega) ?_⟩
      rwa [hmul]
    · rintro (⟨hle', _⟩ | ⟨_, h⟩)
      · omega
      · obtain ⟨hb, ha, _, hab, habc, hS⟩ := S235_le_sound _ h
        dsimp only at hb ha hab habc hS
        rw [hmul] at hS
        exact ⟨ha, hb, hab.symm, by omega, hS⟩

/-- All ordered coprime positive solutions of `a + b = c` with prime support in `{2, 3, 5, 7}` (`125` total). -/
theorem S2357_iff (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧ (a * b * c).primeFactors ⊆ {2, 3, 5, 7}) ↔
      (a, b, c) ∈ S2357Sols := by
  rw [S2357Sols, mem_symmExpand_iff (fun t ht => (S2357_le_sound t ht).2.2.1)]
  rcases le_or_gt a b with hle | hlt
  · constructor
    · rintro ⟨ha, hb, hab, habc, hS⟩
      exact Or.inl ⟨hle, S2357_le_complete ha hb hle hab habc hS⟩
    · rintro (⟨_, h⟩ | ⟨hlt', _⟩)
      · obtain ⟨ha, hb, _, hab, habc, hS⟩ := S2357_le_sound _ h
        exact ⟨ha, hb, hab, habc, hS⟩
      · omega
  · have hmul : b * a * c = a * b * c := by ring
    constructor
    · rintro ⟨ha, hb, hab, habc, hS⟩
      refine Or.inr ⟨hlt, S2357_le_complete hb ha hlt.le hab.symm (by omega) ?_⟩
      rwa [hmul]
    · rintro (⟨hle', _⟩ | ⟨_, h⟩)
      · omega
      · obtain ⟨hb, ha, _, hab, habc, hS⟩ := S2357_le_sound _ h
        dsimp only at hb ha hab habc hS
        rw [hmul] at hS
        exact ⟨ha, hb, hab.symm, by omega, hS⟩

/-! ### Complete classification of *abc*-hits (`rad(abc) < c`) -/

/-- *abc*-hits (`a ≤ b`) with prime support in `{2, 3}`. -/
def S23Hits : List (ℕ × ℕ × ℕ) := [(1, 8, 9)]

/-- *abc*-hits (`a ≤ b`) with prime support in `{2, 3, 5}`. -/
def S235Hits : List (ℕ × ℕ × ℕ) := [(1, 8, 9), (5, 27, 32), (1, 80, 81), (3, 125, 128)]

/-- *abc*-hits (`a ≤ b`) with prime support in `{2, 3, 5, 7}` (`17` total). -/
def S2357Hits : List (ℕ × ℕ × ℕ) := [
  (1, 8, 9), (5, 27, 32), (1, 48, 49), (1, 63, 64), (1, 80, 81),
  (32, 49, 81), (3, 125, 128), (1, 224, 225), (2, 243, 245), (7, 243, 250),
  (81, 175, 256), (100, 243, 343), (32, 343, 375), (49, 576, 625), (5, 1024, 1029),
  (1, 2400, 2401), (1, 4374, 4375)
]

theorem S23_hits_check : ∀ t ∈ S23SolsLE,
    (radical (t.1 * t.2.1 * t.2.2) < t.2.2 ↔ t ∈ S23Hits) := by
  decide +kernel

theorem S235_hits_check : ∀ t ∈ S235SolsLE,
    (radical (t.1 * t.2.1 * t.2.2) < t.2.2 ↔ t ∈ S235Hits) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem S2357_hits_check : ∀ t ∈ S2357SolsLE,
    (radical (t.1 * t.2.1 * t.2.2) < t.2.2 ↔ t ∈ S2357Hits) := by
  decide +kernel

theorem S23_hits_sub : ∀ t ∈ S23Hits, t ∈ S23SolsLE := by decide
theorem S235_hits_sub : ∀ t ∈ S235Hits, t ∈ S235SolsLE := by decide
theorem S2357_hits_sub : ∀ t ∈ S2357Hits, t ∈ S2357SolsLE := by decide

/-- The only *abc*-hit (`a ≤ b`) with prime support in `{2, 3}` is `1 + 8 = 9`. -/
theorem abc_hits_23 (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧
        (a * b * c).primeFactors ⊆ {2, 3} ∧ radical (a * b * c) < c) ↔
      (a, b, c) ∈ S23Hits := by
  constructor
  · rintro ⟨ha, hb, hle, hab, habc, hS, hrad⟩
    exact (S23_hits_check _ (S23_le_complete ha hb hle hab habc hS)).1 hrad
  · intro h
    have hmem := S23_hits_sub _ h
    obtain ⟨ha, hb, hle, hab, habc, hS⟩ := S23_le_sound _ hmem
    exact ⟨ha, hb, hle, hab, habc, hS, (S23_hits_check _ hmem).2 h⟩

/-- The *abc*-hits (`a ≤ b`) with prime support in `{2, 3, 5}` are the 4 triples in `S235Hits`. -/
theorem abc_hits_235 (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧
        (a * b * c).primeFactors ⊆ {2, 3, 5} ∧ radical (a * b * c) < c) ↔
      (a, b, c) ∈ S235Hits := by
  constructor
  · rintro ⟨ha, hb, hle, hab, habc, hS, hrad⟩
    exact (S235_hits_check _ (S235_le_complete ha hb hle hab habc hS)).1 hrad
  · intro h
    have hmem := S235_hits_sub _ h
    obtain ⟨ha, hb, hle, hab, habc, hS⟩ := S235_le_sound _ hmem
    exact ⟨ha, hb, hle, hab, habc, hS, (S235_hits_check _ hmem).2 h⟩

/-- The *abc*-hits (`a ≤ b`) with prime support in `{2, 3, 5, 7}` across all `c ∈ ℕ` are
precisely the 17 triples in `S2357Hits`. -/
theorem abc_hits_2357 (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ a ≤ b ∧ Nat.Coprime a b ∧ a + b = c ∧
        (a * b * c).primeFactors ⊆ {2, 3, 5, 7} ∧ radical (a * b * c) < c) ↔
      (a, b, c) ∈ S2357Hits := by
  constructor
  · rintro ⟨ha, hb, hle, hab, habc, hS, hrad⟩
    exact (S2357_hits_check _ (S2357_le_complete ha hb hle hab habc hS)).1 hrad
  · intro h
    have hmem := S2357_hits_sub _ h
    obtain ⟨ha, hb, hle, hab, habc, hS⟩ := S2357_le_sound _ hmem
    exact ⟨ha, hb, hle, hab, habc, hS, (S2357_hits_check _ hmem).2 h⟩

end ABC.SUnit

#print axioms ABC.SUnit.S23_iff
#print axioms ABC.SUnit.S235_iff
#print axioms ABC.SUnit.S2357_iff
#print axioms ABC.SUnit.abc_hits_23
#print axioms ABC.SUnit.abc_hits_235
#print axioms ABC.SUnit.abc_hits_2357
