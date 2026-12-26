module

public import TensorFlatteningTests.Triple
public import TensorFlatteningTests.Capacity

/-! Consequences for non-uniform dimensions. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

variable {I H : Type*} [Fintype I] [Fintype H] {X : I → H → Bool} {n : I → ℕ}

/-- An endpoint can be included in the projection whenever it has dimension at least three. -/
def extra (a : ℕ) : ℕ := if 3 ≤ a then 1 else 0

theorem mixed_bound (hf : Four X) (ht : Triple n X) (hd : 4 ≤ Fintype.card I) {i j : I}
    (ij : i ≠ j) :
    Fintype.card I - 2 + extra (n i) + extra (n j) ≤ 2 ^ #(diff X i j) := by
  classical
  let R := (univ \ {i,j}) ∪ ((if 3 ≤ n i then {i} else ∅) ∪
    (if 3 ≤ n j then {j} else ∅) : Finset I)
  have hc : #R = Fintype.card I - 2 + extra (n i) + extra (n j) := by
    have he : #(univ \ {i,j}) = Fintype.card I - 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair ij]
    unfold R extra
    split_ifs <;> simp [union_singleton, ij, ij.symm, card_insert_of_notMem, he]
  have mem (r : I) (hr : r ∈ R) : (r = i → 3 ≤ n i) ∧ (r = j → 3 ≤ n j) := by
    unfold R at hr
    split_ifs at hr <;> simp_all only [mem_union, mem_singleton, mem_sdiff, mem_univ,
      notMem_empty, mem_insert] <;> grind
  have ne (r : I) (hr : r ∈ R) (s : I) (rs : r ≠ s) (eq : ∀ a ∈ diff X i j, X r a = X s a) :
      r ≠ i ∧ r ≠ j := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp (hf.injective hd |>.ne ij)
    constructor
    · rintro rfl
      by_cases sj : s = j
      · exact ha ((eq a (mem_diff.mpr ha)).trans (by rw [sj]))
      obtain ⟨b, hb, hb'⟩ := ht ((mem _ hr).1 rfl) ij rs (Ne.symm sj)
      exact hb' (eq b (mem_diff.mpr hb))
    rintro rfl
    by_cases si : s = i
    · exact ha ((eq a (mem_diff.mpr ha)).trans (by rw [si])).symm
    obtain ⟨b, hb, hb'⟩ := ht ((mem _ hr).2 rfl) ij.symm rs (Ne.symm si)
    exact hb' (eq b (mem_diff.mpr hb.symm))
  rw [← hc]
  apply projection_bound X
  intro r hr s hs eq
  by_contra rs
  have h1 := ne r hr s rs eq
  have h2 := ne s hs r (Ne.symm rs) (fun a ha => (eq a ha).symm)
  exact rs (hf.project ij h1.1 h1.2 h2.1 h2.2 eq)

theorem mixed_fifteen (n : I → ℕ) (hn : Fintype.card H = 15) :
    (∃ X : I → H → Bool, Four X ∧ Triple n X) ↔ Fintype.card I ≤ 64 := by
  refine ⟨fun ⟨_, h, _⟩ => h.max_rows hn.le, fun hd => ?_⟩
  obtain ⟨X, h⟩ := (fifteen_iff I H hn).2.mpr hd
  exact ⟨X, h.four, fun _ _ _ _ ij ir _ => h ij ir⟩

variable [DecidableEq I] {K : Type*} [Field K]

theorem Detects.lower (h : Detects K n X) (hd : ∀ i, 2 ≤ n i) :
    (64 ≤ Fintype.card I → 15 ≤ Fintype.card H) ∧
    (65 ≤ Fintype.card I → 16 ≤ Fintype.card H) := by
  constructor
  · intro h64
    by_contra! hu
    have := (h.four hd).max_rows14 (by omega)
    omega
  intro h65
  by_contra! hu
  have := h.max_axes hd (by omega)
  omega

theorem Detects.distance (h : Detects K n X) (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I)
    {i j : I} (ij : i ≠ j) :
    Fintype.card I - 2 + extra (n i) + extra (n j) ≤ 2 ^ #(diff X i j) :=
  mixed_bound (h.four hd) (h.triple hd) h4 ij

end TensorFlatteningTests
