module

public import TensorFlatteningTests.Labels

/-! An edge of length six determines the majority on every pair of its columns. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

variable {I H : Type*} [Fintype I] [Fintype H] {X : I → H → Bool}

theorem Four.min_dist (h : Four X) (hd : Fintype.card I = 65) {i j : I} (ij : i ≠ j) :
    6 ≤ #(diff X i j) := by
  have hl := h.bound ij
  by_contra! hs
  have hu : 2 ^ #(diff X i j) ≤ (2 : ℕ) ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Columns with the same equality pattern at row i as in a majority of rows. -/
def agree (X : I → H → Bool) (i : I) (a b : H) : Finset I :=
  {r | (X r a == X r b) = (X i a == X i b)}

def win (X : I → H → Bool) (i : I) (a : H) : Finset H :=
  {b | 33 ≤ #(agree X i a b)}

private theorem parity (u v w z : Bool) (h : u ≠ w) :
    (u == v) = (w == z) ↔ v ≠ z := by
  cases u <;> cases v <;> cases w <;> cases z <;> simp_all

variable [DecidableEq I] [DecidableEq H]

/-- The minority pattern cannot occur at either endpoint. Deleting the second
column leaves an injective projection on the rows with that pattern. -/
theorem Four.majority (h : Four X) (hd : Fintype.card I = 65) {i j : I}
    (h6 : #(diff X i j) = 6) {a b : H} (ha : a ∈ diff X i j) (hb : b ∈ diff X i j) :
    b ∈ win X i a := by
  have hij : i ≠ j := fun e => mem_diff.mp ha (by rw [e])
  let R := univ \ agree X i a b
  have outside (r : I) (hr : r ∈ R) : r ≠ i ∧ r ≠ j ∧
      (X r a == X r b) ≠ (X i a == X i b) := by
    have ne : (X r a == X r b) ≠ (X i a == X i b) := by
      simpa [R, agree] using hr
    refine ⟨fun e => ne (by rw [e]), ?_, ne⟩
    intro e
    apply ne
    rw [e]
    exact ((parity _ _ _ _ (mem_diff.mp ha)).mpr (mem_diff.mp hb)).symm
  have hl : #R ≤ 2 ^ #((diff X i j).erase b) := by
    apply projection_bound X
    intro r hr s hs eq
    obtain ⟨ri, rj, rn⟩ := outside r hr
    obtain ⟨si, sj, sn⟩ := outside s hs
    apply h.project hij ri rj si sj
    intro c hc
    by_cases cb : c = b
    · subst c
      by_cases ab : a = b
      · rw [ab] at rn
        simp at rn
      have ea := eq a (mem_erase.mpr ⟨ab, ha⟩)
      rw [ea] at rn
      exact (show ∀ u v w t : Bool, (u == v) ≠ t → (u == w) ≠ t → v = w by decide)
        _ _ _ _ rn sn
    exact eq c (mem_erase.mpr ⟨cb, hc⟩)
  rw [card_erase_of_mem hb, h6] at hl
  unfold R at hl
  rw [card_sdiff_of_subset (subset_univ _), card_univ, hd] at hl
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

omit [DecidableEq H] in
private theorem split (X : I → H → Bool) (hd : Fintype.card I = 65)
    {i j : I} {a b : H} (ha : a ∈ diff X i j) (hb : b ∉ diff X i j) :
    b ∈ win X i a ↔ b ∉ win X j a := by
  have ne : (X i a == X i b) ≠ (X j a == X j b) :=
    fun e => hb (mem_diff.mpr ((parity _ _ _ _ (mem_diff.mp ha)).mp e))
  have e : agree X j a b = univ \ agree X i a b := by
    ext r
    simp only [agree, mem_filter, mem_univ, true_and, mem_sdiff]
    exact (show ∀ u v w : Bool, v ≠ w → (u = w ↔ u ≠ v) by decide) _ _ _ ne
  simp only [win, mem_filter, mem_univ, true_and, e, card_sdiff_of_subset (subset_univ _),
    card_univ, hd]
  omega

theorem Four.vote_sum (h : Four X) (hd : Fintype.card I = 65) {i j : I}
    (h6 : #(diff X i j) = 6) {a : H} (ha : a ∈ diff X i j) :
    #(win X i a) + #(win X j a) = Fintype.card H + 6 := by
  have hh (b : H) (hb : b ∈ diff X i j) : b ∈ win X i a ∧ b ∈ win X j a := by
    refine ⟨h.majority hd h6 ha hb, ?_⟩
    rw [diff_comm] at h6 ha hb
    exact h.majority hd h6 ha hb
  have hU : win X i a ∪ win X j a = univ := by
    ext b
    simp only [mem_union, mem_univ, iff_true]
    by_cases hb : b ∈ diff X i j
    · exact .inl (hh b hb).1
    rw [split X hd ha hb]
    exact or_iff_not_imp_left.mpr not_not.mp
  have hI : win X i a ∩ win X j a = diff X i j := by
    ext b
    rw [mem_inter]
    refine ⟨fun h' => ?_, hh b⟩
    by_contra hb
    exact (split X hd ha hb).mp h'.1 h'.2
  rw [← card_union_add_card_inter, hU, hI, h6, card_univ]

end TensorFlatteningTests
