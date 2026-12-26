module

public import TensorFlatteningTests.Equality
public import TensorFlatteningTests.Construction

/-! The length fourteen distance distribution is incompatible with separation. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

variable {I H : Type*} [Fintype I] [Fintype H] {X : I → H → Bool}

theorem Four.impossible14 (h : Four X) (hd : Fintype.card I = 64)
    (hn : Fintype.card H = 14) : False := by
  classical
  have hm (i j : I) (ij : i ≠ j) : 6 ≤ #(diff X i j) := by
    have hl := h.bound ij
    by_contra! hs
    have hu : 2 ^ #(diff X i j) ≤ (2 : ℕ) ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let A : Finset I := {j | #(diff X i j) = 6}
  have ha : #A = 42 := (distribution X hd hn hm i).1
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #A by omega)
  have h6 : #(diff X i j) = 6 := (mem_filter.mp hj).2
  have ij : i ≠ j := by rintro rfl; simp at h6
  let B : Finset I := {k | #(diff X j k) = 8}
  have hb : #B = 7 := (distribution X hd hn hm j).2.1
  let R := A \ insert j B
  have hr : 34 ≤ #R := by
    have h1 := card_insert_le j B
    have h2 : #(insert j B ∩ A) ≤ #(insert j B) := card_le_card inter_subset_left
    unfold R
    rw [card_sdiff]
    omega
  let S := diff X i j
  let F (k : I) := S ∩ diff X i k
  have hs : #S = 6 := h6
  have req (k : I) (hk : k ∈ R) : k ≠ i ∧ k ≠ j ∧
      #(diff X i k) = 6 ∧ #(diff X j k) ≠ 8 := by
    simp only [R, A, B, mem_sdiff, mem_insert, mem_filter, mem_univ, true_and, not_or] at hk
    refine ⟨?_, hk.2.1, hk.1, hk.2.2⟩
    rintro rfl
    simp at hk
  have map : Set.MapsTo F (R : Set I) (↑(S.powersetCard 1 ∪ S.powersetCard 3)) := by
    intro k hk
    obtain ⟨_, kj, ik, ne⟩ := req k hk
    have ht := (equality14 X hd hn hm).1 j k kj.symm
    have hv := distance_identity X i j k
    have hi := card_union_add_card_inter S (diff X i k)
    change #S + _ + _ = 2 * #(S ∪ diff X i k) at hv
    have hw : #(F k) = 1 ∨ #(F k) = 3 := by unfold F; omega
    exact mem_union.mpr (hw.imp (fun a => mem_powersetCard.mpr ⟨inter_subset_left, a⟩)
      (fun b => mem_powersetCard.mpr ⟨inter_subset_left, b⟩))
  have inj : Set.InjOn F (R : Set I) := by
    intro k hk l hl e
    obtain ⟨ki,kj,_⟩ := req k hk
    obtain ⟨li,lj,_⟩ := req l hl
    apply h.project ij ki kj li lj
    intro a ha
    have ht : (X i a ≠ X k a) ↔ (X i a ≠ X l a) := by
      have hw : a ∈ F k ↔ a ∈ F l := by rw [e]
      simpa only [F, S, mem_inter, ha, true_and, mem_diff] using hw
    exact (show ∀ x y z : Bool, ((x ≠ y) ↔ (x ≠ z)) → y = z by decide) _ _ _ ht
  have hu := (card_le_card_of_injOn F map inj).trans (card_union_le _ _)
  rw [card_powersetCard, card_powersetCard, hs] at hu
  exact (show ¬(34 ≤ Nat.choose 6 1 + Nat.choose 6 3) by decide) (hr.trans hu)

theorem Four.max_rows14 (h : Four X) (hn : Fintype.card H ≤ 14) :
    Fintype.card I ≤ 63 := by
  classical
  by_contra! hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 64) ≤ Fintype.card I by simp; omega)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card H ≤ Fintype.card (Fin 14) by simpa)
  let Y : Fin 64 → Fin 14 → Bool := fun i => Function.extend f (X (e i)) (fun _ => false)
  have he (i : Fin 64) (a : H) : Y i (f a) = X (e i) a := f.injective.extend_apply _ _ _
  have hy : Four Y := by
    intro i j r s ij rs ri rj si sj
    obtain ⟨a, ha, hb⟩ := h.restrict e ij rs ri rj si sj
    refine ⟨f a, ?_, ?_⟩
    · rw [he, he]; exact ha
    rw [he, he]; exact hb
  exact hy.impossible14 (by simp) (by simp)

end TensorFlatteningTests
