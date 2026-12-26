module

public import TensorFlatteningTests.Witness

/-! Orientation and redundancy of cuts. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

variable {I H : Type*} [Fintype I] {K : Type*} [Field K] {n : I → ℕ}

theorem rank_constant [DecidableEq I] (T : Tensor K n) (b : Bool) :
    (flat T (fun _ => b)).rank ≤ 1 := by
  cases b
  · apply (Matrix.rank_le_card_height _).trans
    apply Fintype.card_le_one_iff_subsingleton.mpr
    exact ⟨fun _ _ => funext (fun i => by have := i.2; contradiction)⟩
  apply (Matrix.rank_le_card_width _).trans
  apply Fintype.card_le_one_iff_subsingleton.mpr
  exact ⟨fun _ _ => funext (fun i => by have := i.2; contradiction)⟩

theorem rank_flip [DecidableEq I] (T : Tensor K n) (c : I → Bool) (z : Index n) :
    (flat T (fun i => !(c i))).rank = (flat T c).rank := by
  have he : padded T (fun i => !(c i)) = (padded T c).transpose := by
    ext x y
    change T (stitch _ x y) = T (stitch c y x)
    congr 1
    funext i
    cases h : c i <;> simp [stitch, h]
  rw [← rank_padded _ _ z, ← rank_padded T c z, he, Matrix.rank_transpose]

variable [Fintype H] {X : I → H → Bool}

theorem Four.essential (h : Four X) (hd : Fintype.card I = 64)
    (hn : Fintype.card H = 15) (a : H) :
    ∃ i j r s : I, i ≠ j ∧ r ≠ s ∧ r ≠ i ∧ r ≠ j ∧ s ≠ i ∧ s ≠ j ∧
      ∀ b, (X i b ≠ X j b ∧ X r b ≠ X s b) ↔ b = a := by
  classical
  let B := univ.erase a
  let Y (i : I) (b : B) := X i b
  have hy : ¬ Four Y := by
    intro hh
    have he : Fintype.card B ≤ 14 := by
      rw [Fintype.card_coe]
      unfold B
      rw [card_erase_of_mem (mem_univ _), card_univ, hn]
    have := hh.max_rows14 he
    omega
  unfold Four at hy
  push Not at hy
  obtain ⟨i,j,r,s,ij,rs,ri,rj,si,sj,ne⟩ := hy
  have only (b : H) (hb : X i b ≠ X j b ∧ X r b ≠ X s b) : b = a := by
    by_contra ba
    exact hb.2 (ne ⟨b, mem_erase.mpr ⟨ba, mem_univ b⟩⟩ hb.1)
  obtain ⟨c, hc⟩ := h ij rs ri rj si sj
  exact ⟨i,j,r,s,ij,rs,ri,rj,si,sj,fun b => ⟨only b, fun ba => by rwa [ba, ← only c hc]⟩⟩

theorem Four.irredundant (h : Four X) (hd : Fintype.card I = 64)
    (hn : Fintype.card H = 15) (a : H) :
    (∃ i j, X i a ≠ X j a) ∧
    ∀ b, b ≠ a → ¬ (∀ i, X i a = X i b) ∧ ¬ (∀ i, X i a = !(X i b)) := by
  obtain ⟨i,j,r,s,_,_,_,_,_,_,hw⟩ := h.essential hd hn a
  obtain ⟨ij,rs⟩ := (hw a).mpr rfl
  refine ⟨⟨i,j,ij⟩, ?_⟩
  intro b ne
  constructor <;> intro e <;> apply ne <;> apply (hw b).mp
  · exact ⟨fun he => ij (by rw [e i, e j, he]), fun he => rs (by rw [e r, e s, he])⟩
  exact ⟨fun he => ij (by rw [e i, e j, he]), fun he => rs (by rw [e r, e s, he])⟩

end TensorFlatteningTests
