module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Binary labels of the axes and the simultaneous separation of disjoint pairs. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

variable {I H : Type*} (X : I → H → Bool)

/-- The two pairs are ordered only to avoid taking a quotient. -/
def Four : Prop :=
  ∀ ⦃i j r s : I⦄, i ≠ j → r ≠ s → r ≠ i → r ≠ j → s ≠ i → s ≠ j →
    ∃ a, X i a ≠ X j a ∧ X r a ≠ X s a

/-- All pairs, including those with a common endpoint. -/
def Strong : Prop :=
  ∀ ⦃i j r s : I⦄, i ≠ j → r ≠ s → ∃ a, X i a ≠ X j a ∧ X r a ≠ X s a

variable {X}

theorem Strong.four (h : Strong X) : Four X := fun _ _ _ _ ij rs _ _ _ _ => h ij rs

theorem Four.restrict {J : Type*} (h : Four X) (e : J ↪ I) : Four (X ∘ e) :=
  fun _ _ _ _ ij rs ri rj si sj => h (e.injective.ne ij) (e.injective.ne rs)
    (e.injective.ne ri) (e.injective.ne rj) (e.injective.ne si) (e.injective.ne sj)

variable [Fintype H]

/-- The columns that separate two rows. -/
def diff (X : I → H → Bool) (i j : I) : Finset H := {a | X i a ≠ X j a}

@[simp] theorem mem_diff {i j : I} {a : H} : a ∈ diff X i j ↔ X i a ≠ X j a := by
  simp [diff]

theorem diff_comm (X : I → H → Bool) (i j : I) : diff X i j = diff X j i := by
  ext a
  simp [ne_comm]

@[simp] theorem diff_self (X : I → H → Bool) (i : I) : diff X i i = ∅ := by
  simp [diff]

omit [Fintype H] in
theorem Four.injective [Fintype I] (h : Four X) (hd : 4 ≤ Fintype.card I) : Function.Injective X := by
  classical
  intro i j eq
  by_contra ij
  have hl : 1 < #(univ \ {i, j}) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair ij]
    omega
  obtain ⟨r, hr, s, hs, rs⟩ := one_lt_card.mp hl
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hr hs
  obtain ⟨a, ha, _⟩ := h ij rs hr.1 hr.2 hs.1 hs.2
  exact ha (congrFun eq a)

omit [Fintype H] in
theorem projection_bound (X : I → H → Bool) (R : Finset I) (D : Finset H)
    (hin : ∀ r ∈ R, ∀ s ∈ R, (∀ a ∈ D, X r a = X s a) → r = s) : #R ≤ 2 ^ #D := by
  classical
  let f : R → D → Bool := fun r a => X r a
  have hf : Function.Injective f := by
    intro r s he
    exact Subtype.ext (hin r r.property s s.property (fun a ha => congrFun he ⟨a, ha⟩))
  simpa using Fintype.card_le_of_injective f hf

theorem Four.project (h : Four X) {i j r s : I} (ij : i ≠ j)
    (ri : r ≠ i) (rj : r ≠ j) (si : s ≠ i) (sj : s ≠ j)
    (eq : ∀ a ∈ diff X i j, X r a = X s a) : r = s := by
  by_contra rs
  obtain ⟨a, ha, hn⟩ := h ij rs ri rj si sj
  exact hn (eq a (mem_diff.mpr ha))

theorem Four.bound [Fintype I] (h : Four X) {i j : I} (ij : i ≠ j) :
    Fintype.card I - 2 ≤ 2 ^ #(diff X i j) := by
  classical
  have he : #(univ \ {i, j}) = Fintype.card I - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair ij]
  rw [← he]
  apply projection_bound X
  intro r hr s hs
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hr hs
  exact h.project ij hr.1 hr.2 hs.1 hs.2

theorem Strong.bound [Fintype I] (h : Strong X) {i j : I} (ij : i ≠ j) :
    Fintype.card I ≤ 2 ^ #(diff X i j) := by
  rw [← card_univ]
  apply projection_bound X
  intro r _ s _ eq
  by_contra rs
  obtain ⟨a, ha, hn⟩ := h ij rs
  exact hn (eq a (mem_diff.mpr ha))

end TensorFlatteningTests
