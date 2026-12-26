module

public import TensorFlatteningTests.Mixed

/-! Exactly which tests detect the two specified classes of witnesses. -/

@[expose] public section

namespace TensorFlatteningTests

variable {I H : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K] {n : I → ℕ}

/-- Every tensor in the two explicit families fails at least one selected test. -/
def Hits (K : Type*) [Field K] (n : I → ℕ) (X : I → H → Bool) : Prop :=
  (∀ ⦃i j r s : I⦄, i ≠ j → r ≠ s → r ≠ i → r ≠ j → s ≠ i → s ≠ j →
    ∃ a, 2 < (flat (n := n) (bell K i j * bell K r s) (fun l => X l a)).rank) ∧
  (∀ ⦃i j r : I⦄, 3 ≤ n i → i ≠ j → i ≠ r → j ≠ r →
    ∃ a, 2 < (flat (n := n) (tripleMask K i j r) (fun l => X l a)).rank)

theorem hits_iff (X : I → H → Bool) (hd : ∀ i, 2 ≤ n i) :
    Hits K n X ↔ Four X ∧ Triple n X := by
  constructor
  · rintro ⟨hp,ht⟩
    constructor
    · intro i j r s ij rs ri rj si sj
      obtain ⟨a, ha⟩ := hp ij rs ri rj si sj
      exact ⟨a, (bell_hit hd ri rj si sj _).mp ha⟩
    intro i j r hi ij ir jr
    obtain ⟨a, ha⟩ := ht hi ij ir jr
    exact ⟨a, (triple_hit hd hi ij ir jr _).mp ha⟩
  rintro ⟨hp,ht⟩
  constructor
  · intro i j r s ij rs ri rj si sj
    obtain ⟨a, ha⟩ := hp ij rs ri rj si sj
    exact ⟨a, (bell_hit hd ri rj si sj _).mpr ha⟩
  intro i j r hi ij ir jr
  obtain ⟨a, ha⟩ := ht hi ij ir jr
  exact ⟨a, (triple_hit hd hi ij ir jr _).mpr ha⟩

theorem Detects.hits {X : I → H → Bool} (h : Detects K n X) (hd : ∀ i, 2 ≤ n i) :
    Hits K n X := (hits_iff X hd).mpr ⟨h.four hd, h.triple hd⟩

variable [Fintype H]

theorem hits_fifteen (K : Type*) [Field K] (hd : ∀ i, 2 ≤ n i) (hn : Fintype.card H = 15) :
    (∃ X : I → H → Bool, Hits K n X) ↔ Fintype.card I ≤ 64 := by
  simp_rw [hits_iff _ hd]
  exact mixed_fifteen n hn

theorem Hits.lower {X : I → H → Bool} (h : Hits K n X) (hd : ∀ i, 2 ≤ n i)
    (hc : 64 ≤ Fintype.card I) : 15 ≤ Fintype.card H := by
  by_contra! hu
  have := ((hits_iff X hd).mp h).1.max_rows14 (by omega)
  omega

end TensorFlatteningTests
