module

public import TensorFlatteningTests.Quartets
public import TensorFlatteningTests.Active

/-! Cuts with a small side and the boundary cases of two or three axes. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset Sufficiency

variable {I H K : Type*} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ} {X : I → H → Bool}

def shortSides (I : Type*) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  univ.powersetCard 1 ∪ univ.powersetCard 2 ∪ univ.powersetCard 3

theorem mem_shortSides (s : Finset I) : s ∈ shortSides I ↔ 1 ≤ #s ∧ #s ≤ 3 := by
  simp only [shortSides,mem_union,mem_powersetCard,subset_univ,true_and]
  omega

def shortCuts (r : I) : Finset (Finset I) :=
  (shortSides I).image (fun s => away r (fun i => decide (i ∈ s)))

theorem shortCuts_count (r : I) (hd : 7 ≤ Fintype.card I) :
    #(shortCuts r) = (Fintype.card I).choose 1 + (Fintype.card I).choose 2 +
      (Fintype.card I).choose 3 := by
  have hin : #(shortCuts r) = #(shortSides I) := by
    apply card_image_iff.mpr
    intro s hs t ht he
    have hs' := (mem_shortSides s).mp hs
    have ht' := (mem_shortSides t).mp ht
    rcases (away_eq r _ _).mp he with h|h
    · ext i
      simpa using congrFun h i
    have full : s ∪ t = univ := by
      ext i
      have hh := congrFun h i
      by_cases hi : i ∈ t <;> simp_all
    have hle := card_union_le s t
    rw [full,card_univ] at hle
    omega
  rw [hin,shortSides,card_union_of_disjoint,card_union_of_disjoint]
  · simp [card_powersetCard]
  all_goals
    apply disjoint_left.mpr
    intro s hs ht
    simp only [mem_union,mem_powersetCard,subset_univ,true_and] at hs ht
    omega

theorem shortCuts_count_64 (r : I) (hd : Fintype.card I = 64) :
    #(shortCuts r) = 43744 := by
  rw [shortCuts_count r (by omega), hd]
  decide +kernel

theorem tiny_cut (hd : Fintype.card I ≤ 3) (c : I → Bool) :
    (∃ b, c = fun _ => b) ∨ ∃ i, c = axis i ∨ c = fun j => !(axis i j) := by
  have side (b : Bool) (h : #{i | c i = b} ≤ 1) :
      (∃ x, c = fun _ => x) ∨ ∃ i, c = axis i ∨ c = fun j => !(axis i j) := by
    rcases Nat.eq_zero_or_pos #{i | c i = b} with hz|hp
    · refine Or.inl ⟨!b, funext fun i => ?_⟩
      have ne : c i ≠ b := fun e => by
        have hm := card_pos.mpr (show ({i | c i = b} : Finset I).Nonempty from
          ⟨i, mem_filter.mpr ⟨mem_univ i,e⟩⟩)
        omega
      cases b <;> cases e : c i <;> simp_all
    obtain ⟨i,hi⟩ := card_eq_one.mp (show #{i | c i = b} = 1 by omega)
    have hh (j : I) : c j = b ↔ j = i := by
      simpa using (show j ∈ ({j | c j = b} : Finset I) ↔ j ∈ ({i} : Finset I) by rw [hi])
    refine Or.inr ⟨i,?_⟩
    cases b
    · right
      funext j
      simp [axis,← hh]
    · left
      funext j
      simp [axis,← hh]
  have ht := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => c i = true)
  simp only [Bool.not_eq_true,card_univ] at ht
  by_cases h : #{i | c i = true} ≤ 1
  · exact side true h
  exact side false (by omega)

theorem detects_three (hd : Fintype.card I = 3) (hn : ∀ i, 2 ≤ n i) :
    Detects K n X ↔ Triple n X := by
  refine ⟨fun h => h.triple hn,fun ht => detects_iff.mpr ?_⟩
  intro T hp c
  have single (i : I) : (flat T (axis i)).rank ≤ 2 := by
    by_cases hi : 3 ≤ n i
    swap
    · exact (rank_axis_le T i).trans (by omega)
    by_cases ha : Active T i
    swap
    · unfold Active at ha
      omega
    obtain ⟨j,r,jr,e⟩ := card_eq_two.mp (show #(univ.erase i) = 2 by simp [hd])
    have other (t) : t ≠ i ↔ t = j ∨ t = r := by
      simpa using (show t ∈ univ.erase i ↔ t ∈ ({j,r} : Finset I) by rw [e])
    obtain ⟨a,aj,ar⟩ := ht hi ((other j).mpr (.inl rfl)).symm ((other r).mpr (.inr rfl)).symm jr
    apply isolated hp ha (a := a)
    intro t _ ne
    rcases (other t).mp ne.symm with rfl|rfl <;> assumption
  rcases tiny_cut hd.le c with ⟨b,rfl⟩|⟨i,h|h⟩
  · exact (rank_constant T b).trans (by decide)
  · rw [h]
    exact single i
  rw [h,rank_flip T _ (base hn)]
  exact single i

theorem detects_two (hd : Fintype.card I = 2) (hn : ∀ i, 2 ≤ n i) :
    Detects K n X ↔ (∃ i, n i ≤ 2) ∨ ∃ a i j, X i a ≠ X j a := by
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp (show #(univ : Finset I) = 2 by simp [hd])
  have cover (l : I) : l = i ∨ l = j := by
    simpa [e] using (show l ∈ ({i,j} : Finset I) by rw [← e]; exact mem_univ _)
  have orient (c : I → Bool) (h : c i ≠ c j) : c = axis i ∨ c = fun l => !(axis i l) := by
    cases hi : c i
    · right
      funext l
      rcases cover l with h|h <;> simp_all [axis, Ne.symm ij]
    left
    funext l
    rcases cover l with h|h <;> simp_all [axis, Ne.symm ij]
  have constant (c : I → Bool) (h : c i = c j) : c = fun _ => c i := by
    funext l
    rcases cover l with rfl|rfl <;> simp [h]
  constructor
  · intro h
    by_contra! bad
    let T : Tensor K n := fun y => if (y i).val = (y j).val then 1 else 0
    let R (u : Fin 3) (l : I) := Fin.castLE (show 3 ≤ n l from bad.1 l) u
    have large := rank_of_identity (base hn) T (axis i) R R (by
      intro u v
      simp [T, stitch, axis, R, ij.symm, Fin.ext_iff])
    have small := detects_iff.mp h T (by
      intro a
      rw [rank_congr T (constant (fun l => X l a) (bad.2 a i j))]
      exact (rank_constant T _).trans (by decide)) (axis i)
    simp only [Fintype.card_fin] at large
    omega
  intro good
  apply detects_iff.mpr
  intro T hp c
  have flip := rank_flip T (axis i) (base hn)
  have single : (flat T (axis i)).rank ≤ 2 := by
    rcases good with ⟨t,ht⟩|⟨a,u,v,ne⟩
    · have h := (rank_axis_le T t).trans ht
      rcases cover t with ht'|ht' <;> subst t
      · exact h
      have rev : axis j = fun l => !(axis i l) := by
        funext l
        rcases cover l with h|h <;> simp_all [axis, Ne.symm ij]
      rwa [rank_congr T rev,flip] at h
    have he : X i a ≠ X j a := by
      intro eq
      have eq' := constant (fun l => X l a) eq
      exact ne ((congrFun eq' u).trans (congrFun eq' v).symm)
    have ha := hp a
    rcases orient (fun l => X l a) he with eq|eq
    · rwa [rank_congr T eq] at ha
    rwa [rank_congr T eq,flip] at ha
  by_cases eij : c i = c j
  · rw [constant c eij]
    exact (rank_constant T _).trans (by decide)
  rcases orient c eij with h|h
  · exact (rank_congr T h).le.trans single
  exact ((rank_congr T h).trans flip).le.trans single

theorem separated_sum {L : Type*} [Fintype L] (z : Index n) (c : I → Bool)
    (T : L → Tensor K n) (h : ∀ a, Separated c (T a)) :
    (flat (∑ a, T a) c).rank ≤ Fintype.card L := by
  choose u v he using h
  let P : Matrix (Index n) L K := Matrix.of (fun x a => u a x)
  let Q : Matrix L (Index n) K := Matrix.of v
  have hf : padded (∑ a, T a) c = P * Q := by
    ext x y
    simp [padded, Matrix.mul_apply, P, Q, he]
  rw [← rank_padded _ _ z,hf]
  exact (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width

theorem bell_exact (hd : ∀ i, 2 ≤ n i) {i j r s : I}
    (ri : r ≠ i) (rj : r ≠ j) (si : s ≠ i) (sj : s ≠ j) (c : I → Bool)
    (ij : c i ≠ c j) (rs : c r ≠ c s) :
    (flat (n := n) (bell K i j * bell K r s) c).rank = 4 := by
  apply le_antisymm _ (bell_large hd ri rj si sj c ij rs)
  let B (i j : I) (a : Fin 2) : Tensor K n := indicator K i a * indicator K j a
  have hb (i j a) : Separated c (B i j a) := (indicator_sep _ _ _).mul (indicator_sep _ _ _)
  have h := separated_sum (base hd) c (fun a : Fin 2 × Fin 2 => B i j a.1 * B r s a.2)
    (fun a => (hb _ _ _).mul (hb _ _ _))
  rw [bell,bell,add_mul]
  simpa [Fintype.sum_prod_type, Fin.sum_univ_two, B,mul_add] using h

theorem triple_exact (hd : ∀ i, 2 ≤ n i) {i j r : I} (hi : 3 ≤ n i)
    (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) (c : I → Bool)
    (e1 : c i ≠ c j) (e2 : c i ≠ c r) :
    (flat (n := n) (tripleMask K i j r) c).rank = 3 := by
  apply le_antisymm _ (triple_large hd hi ij ir jr c e1 e2)
  let B (a : Fin 3) : Tensor K n :=
    indicator K i a * indicator K j (if a = 1 then 1 else 0) * indicator K r (if a = 2 then 1 else 0)
  have h := separated_sum (base hd) c B
    (fun _ => ((indicator_sep _ _ _).mul (indicator_sep _ _ _)).mul (indicator_sep _ _ _))
  simpa [Fin.sum_univ_three, B, tripleMask, bell,add_mul] using h

end TensorFlatteningTests
