module

public import TensorFlatteningTests.Majority
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Count close neighbours via small constant-weight packings. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset
variable {I H : Type*} [DecidableEq H]

private theorem add_set (A B C : Finset H) : #((A ∪ B) ∩ C) ≤ #(A ∩ C) + #(B ∩ C) := by
  rw [union_inter_distrib_right]
  exact card_union_le _ _

private theorem union_four (A B C D : Finset H) :
    #A + #B + #C + #D ≤ #(A ∪ B ∪ C ∪ D) +
    #(A ∩ B) + #(A ∩ C) + #(B ∩ C) + #(A ∩ D) + #(B ∩ D) + #(C ∩ D) := by
  have := card_union_add_card_inter A B
  have u := card_union_add_card_inter (A ∪ B) C
  have v := card_union_add_card_inter (A ∪ B ∪ C) D
  have a := add_set A B C
  have b := add_set A B D
  have c := add_set (A ∪ B) C D
  omega

/-- A packing into a set with a distinguished common coordinate. -/
theorem packing (W : Finset H) (hW : #W ≤ 10) (a : H) (ha : a ∈ W)
    (F : I → Finset H) (R : Finset I)
    (hF : ∀ i ∈ R, a ∈ F i ∧ F i ⊆ W ∧ #(F i) = 6)
    (hU : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 9 ≤ #(F i ∪ F j)) : #R ≤ 3 := by
  let P (i : I) := W \ F i
  have sub (i) (hi : i ∈ R) : P i ⊆ W.erase a := by
    intro b hb
    have ht := mem_sdiff.mp hb
    exact mem_erase.mpr ⟨fun e => ht.2 (e.symm ▸ (hF i hi).1), ht.1⟩
  have sz (i) (hi : i ∈ R) : #(P i) = #W - 6 := by
    rw [show P i = _ from rfl, card_sdiff_of_subset (hF i hi).2.1, (hF i hi).2.2]
  have bound (i) (hi : i ∈ R) (j) (hj : j ∈ R) (ne : i ≠ j) :
      #(P i ∩ P j) + 9 ≤ #W := by
    have he : P i ∩ P j = W \ (F i ∪ F j) := by
      ext b
      simp [P]
      tauto
    have su := union_subset (hF i hi).2.1 (hF j hj).2.1
    rw [he, card_sdiff_of_subset su]
    have hc := card_le_card su
    have hu := hU i hi j hj ne
    omega
  by_contra! hn
  obtain ⟨i,j,k,l,hi,hj,hk,hl,ij,ik,il,jk,jl,kl⟩ := three_lt_card_iff.mp hn
  have hu := card_le_card (union_subset (union_subset (union_subset
    (sub i hi) (sub j hj)) (sub k hk)) (sub l hl))
  rw [card_erase_of_mem ha] at hu
  have he := union_four (P i) (P j) (P k) (P l)
  rw [sz i hi, sz j hj, sz k hk, sz l hl] at he
  have hi1 := bound i hi j hj ij
  have hi2 := bound i hi k hk ik
  have hi3 := bound i hi l hl il
  have hj1 := bound j hj k hk jk
  have hj2 := bound j hj l hl jl
  have hk1 := bound k hk l hl kl
  omega

variable [Fintype I] [Fintype H] [DecidableEq I] {X : I → H → Bool}

omit [DecidableEq I] [Fintype I] in
theorem distance_identity (X : I → H → Bool) (i j k : I) :
    #(diff X i j) + #(diff X i k) + #(diff X j k) =
      2 * #(diff X i j ∪ diff X i k) := by
  have he : diff X j k = (diff X i j ∪ diff X i k) \ (diff X i j ∩ diff X i k) := by
    ext a
    simp only [mem_sdiff, mem_union, mem_inter, mem_diff]
    cases X i a <;> cases X j a <;> cases X k a <;> decide
  have sub : diff X i j ∩ diff X i k ⊆ diff X i j ∪ diff X i k :=
    inter_subset_left.trans subset_union_left
  rw [he, card_sdiff_of_subset sub]
  have := card_union_add_card_inter (diff X i j) (diff X i k)
  have := card_le_card sub
  omega

def near (X : I → H → Bool) (i : I) (a : H) : Finset I :=
  {j | #(diff X i j) = 6 ∧ a ∈ diff X i j ∧ #(win X i a) ≤ 10}

theorem Four.local_bound (h : Four X) (hd : Fintype.card I = 65) (i : I) (a : H) :
    #(near X i a) ≤ 3 := by
  by_cases hW : #(win X i a) ≤ 10
  · have ha : a ∈ win X i a := by simp [win, agree, hd]
    apply packing (win X i a) hW a ha (diff X i)
    · intro j hj
      obtain ⟨_, h6, haj, _⟩ := mem_filter.mp hj
      exact ⟨haj, fun _ hb => h.majority hd h6 haj hb, h6⟩
    intro j hj k hk jk
    have hl := h.min_dist hd jk
    have he := distance_identity X i j k
    rw [(mem_filter.mp hj).2.1, (mem_filter.mp hk).2.1] at he
    omega
  simp [near, hW]

/-- Number of ordered pairs of rows at distance six. -/
def edges (X : I → H → Bool) : ℤ :=
  ∑ i, ∑ j, if #(diff X i j) = 6 then 1 else 0

def charge (X : I → H → Bool) (i j : I) : ℤ :=
  ∑ a, if j ∈ near X i a then 1 else 0

theorem Four.charge_pair (h : Four X) (hd : Fintype.card I = 65) (hn : Fintype.card H = 15)
    (i j : I) : 6 * (if #(diff X i j) = 6 then 1 else 0) ≤
      charge X i j + charge X j i := by
  by_cases h6 : #(diff X i j) = 6
  · simp only [ite_eq_left h6, mul_one, charge, ← sum_add_distrib]
    have he : (6 : ℤ) = ∑ a, if a ∈ diff X i j then (1 : ℤ) else 0 := by
      rw [sum_boole]
      simp [diff] at h6
      simp [h6]
    rw [he]
    apply sum_le_sum
    intro a _
    by_cases ha : a ∈ diff X i j
    · have hc := h.vote_sum hd h6 ha
      rw [hn] at hc
      have hj := ha
      have h6' := h6
      rw [diff_comm] at hj h6'
      simp only [near, mem_filter, mem_univ, h6, h6', ha, hj, true_and, ite_true]
      split_ifs <;> omega
    simp only [ite_eq_right ha]
    split_ifs <;> omega
  have h6' := h6
  rw [diff_comm] at h6'
  simp [h6, h6', charge, near]

theorem Four.edge_bound (h : Four X) (hd : Fintype.card I = 65) (hn : Fintype.card H = 15) :
    edges X ≤ 65 * 15 := by
  have hb (i : I) : ∑ j, charge X i j ≤ 15 * 3 := by
    unfold charge
    rw [sum_comm]
    calc
      _ ≤ ∑ _a : H, (3 : ℤ) := by
        apply sum_le_sum
        intro a _
        rw [sum_boole]
        simpa using (show (#(near X i a) : ℤ) ≤ 3 by exact_mod_cast h.local_bound hd i a)
      _ = _ := by simp [hn]
  have hc : ∑ i, ∑ j, charge X i j ≤ 65 * (15 * 3) := by
    simpa [hd] using sum_le_sum (s := univ) (fun i _ => hb i)
  have hl : 6 * edges X ≤ ∑ i, ∑ j, (charge X i j + charge X j i) := by
    simp only [edges, mul_sum]
    exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => h.charge_pair hd hn i j))
  simp only [sum_add_distrib] at hl
  rw [sum_comm (f := fun i j => charge X j i)] at hl
  omega

end TensorFlatteningTests
