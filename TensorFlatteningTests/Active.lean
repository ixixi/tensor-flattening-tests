module

public import TensorFlatteningTests.Factor

/-!
The active axes of a single tensor. A cut of rank at most one cannot
split them when the tensor passes a four-point separating list of tests.
-/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency
open Finset

variable {I H K : Type*} [Field K] [Fintype I] [DecidableEq I]
    {n : I → ℕ} {T : Tensor K n} {X : I → H → Bool}

/-- A cut isolating one axis. -/
def axis (i : I) (j : I) := decide (j = i)

/-- The predicate is attached to one tensor and is independent of the test list. -/
def Active (T : Tensor K n) (i : I) : Prop := 2 ≤ (flat T (axis i)).rank

/-- No rank-one cut separates this pair of axes. -/
def Linked (T : Tensor K n) (i j : I) : Prop :=
  ∀ c : I → Bool, (flat T c).rank ≤ 1 → c i = c j

theorem active_nonzero {i : I} (hi : Active T i) : T ≠ 0 := by
  intro h
  subst T
  have e : (flat (0 : Tensor K n) (axis i)).rank = 0 := Matrix.rank_zero
  unfold Active at hi
  omega

theorem rank_reverse (h : T ≠ 0) (c : I → Bool) :
    (flat T (fun i => !(c i))).rank = (flat T c).rank := by
  obtain ⟨x,_⟩ := Function.ne_iff.mp h
  exact rank_flip T c x

theorem rank_one_inter {c d : I → Bool} (hc : (flat T c).rank ≤ 1)
    (hd : (flat T d).rank ≤ 1) : (flat T (fun i => c i && d i)).rank ≤ 1 := by
  by_cases h0 : T = 0
  · subst T
    exact (show (flat (0 : Tensor K n) _).rank = 0 from Matrix.rank_zero).le.trans (by decide)
  have h := (rank_split hc d).le.trans hd
  exact le_trans (Nat.le_mul_of_pos_right _ (rank_pos h0 _)) h

/-- If a point is separated from each other point by some rank-one
cut, intersect those cuts to isolate the point. -/
theorem active_partner {i : I} (hi : Active T i) :
    ∃ j, i ≠ j ∧ Linked T i j := by
  by_contra! h
  have h0 := active_nonzero hi
  have cover (U : Finset I) :
      ∃ c : I → Bool, (flat T c).rank ≤ 1 ∧ c i = true ∧
        ∀ j ∈ U, i ≠ j → c j = false := by
    induction U using Finset.induction_on with
    | empty => exact ⟨fun _ => true,rank_constant T true,rfl, by simp⟩
    | @insert j U _ ih =>
      obtain ⟨c,hc,ci,hs⟩ := ih
      by_cases ij : i = j
      · refine ⟨c,hc,ci,fun k hk ik => hs k ?_ ik⟩
        exact (mem_insert.mp hk).resolve_left (fun e => ik (ij.trans e.symm))
      have hj := h j ij
      unfold Linked at hj
      push Not at hj
      obtain ⟨d,hd,ne⟩ := hj
      have hd' : ∃ e : I → Bool, (flat T e).rank ≤ 1 ∧ e i = true ∧ e j = false := by
        cases di : d i
        · exact ⟨fun l => !(d l), by rwa [rank_reverse h0], by simp [di], by
            cases dj : d j <;> grind⟩
        exact ⟨d, hd, di, by cases dj : d j <;> grind⟩
      obtain ⟨e,he,ei,ej⟩ := hd'
      refine ⟨fun k => c k && e k,rank_one_inter hc he, by simp [ci,ei], ?_⟩
      intro k hk ik
      rcases mem_insert.mp hk with rfl | hk
      · simp [ej]
      simp [hs k hk ik]
  obtain ⟨c,hc,ci,hs⟩ := cover univ
  have e : c = axis i := by
    funext j
    by_cases hji : j = i
    · simp [hji,axis,ci]
    simp [axis,hji,hs j (mem_univ _) (Ne.symm hji)]
  rw [e] at hc
  unfold Active at hi
  omega

/-- Every flattening that separates linked axes has rank at least two. -/
theorem Linked.lower {i j : I} (h : Linked T i j) {c : I → Bool} (hc : c i ≠ c j) :
    2 ≤ (flat T c).rank :=
  Nat.le_of_not_lt (fun hr => hc (h c (by omega)))

/-- Core factor argument, independent of the dimensions and number of axes. -/
theorem rank_active_cut (hw : Four X) (hp : Pass X T) {c : I → Bool} {i j : I}
    (hi : Active T i) (hj : Active T j) (hne : c i ≠ c j) :
    2 ≤ (flat T c).rank := by
  by_contra! h
  have hc : (flat T c).rank ≤ 1 := by omega
  obtain ⟨r,ir,hr⟩ := active_partner hi
  obtain ⟨s,js,hs⟩ := active_partner hj
  have ci := hr c hc
  have cj := hs c hc
  obtain ⟨a,har,has⟩ := hw ir js (by grind) (by grind) (by grind) (by grind)
  let d : I → Bool := fun l => X l a
  have h4 : 4 ≤ (flat T d).rank := by
    rw [← rank_split hc d]
    cases hci : c i
    · have hcj : c j = true := by cases hg : c j <;> grind
      exact Nat.mul_le_mul (hs.lower (by simp [d,← cj,hcj,has]))
        (hr.lower (by simp [d,← ci,hci,har]))
    have hcj : c j = false := by cases hg : c j <;> grind
    exact Nat.mul_le_mul (hr.lower (by simp [d,← ci,hci,har]))
      (hs.lower (by simp [d,← cj,hcj,has]))
  exact absurd (h4.trans (hp a)) (by decide)

theorem rank_congr {c d : I → Bool} (T : Tensor K n) (e : c = d) :
    (flat T c).rank = (flat T d).rank :=
  congrArg (fun k => (flat T k).rank) e

/-- Deleting an inactive axis from a cut does not change the rank. -/
theorem rank_drop {i : I} (hi : ¬ Active T i) (d : I → Bool) :
    (flat T (fun j => !axis i j && d j)).rank = (flat T d).rank := by
  by_cases h0 : T = 0
  · subst T
    rw [show (flat (0 : Tensor K n) _).rank = 0 from Matrix.rank_zero]
    exact Matrix.rank_zero.symm
  have ha : (flat T (axis i)).rank ≤ 1 := by unfold Active at hi; omega
  have hb : (flat T (fun j => axis i j && d j)).rank = 1 := by
    apply le_antisymm _ (rank_pos h0 _)
    cases hd : d i
    · have e : (fun j => axis i j && d j) = (fun _ => false) := by
        funext j
        by_cases e : j = i <;> simp [axis,e,hd]
      rw [rank_congr T e]
      exact rank_constant T false
    have e : (fun j => axis i j && d j) = axis i := by
      funext j
      by_cases e : j = i <;> simp [axis,e,hd]
    rwa [rank_congr T e]
  simpa only [hb,one_mul] using rank_split ha d

/-- All inactive axes can be relabelled independently. -/
theorem rank_agree_active {c d : I → Bool} (e : ∀ i, Active T i → c i = d i) :
    (flat T c).rank = (flat T d).rank := by
  have restrict (U : Finset I) (h : ∀ i ∈ U, ¬ Active T i) (b : I → Bool) :
      (flat T (fun j => decide (j ∉ U) && b j)).rank = (flat T b).rank := by
    induction U using Finset.induction_on with
    | empty => exact rank_congr T (funext fun j => by simp)
    | @insert i U _ ih =>
      have hf : (fun j => decide (j ∉ insert i U) && b j) =
          fun j => !axis i j && (decide (j ∉ U) && b j) := by
        funext j
        by_cases e : j = i <;> simp [axis,e]
      rw [rank_congr T hf,rank_drop (h i (mem_insert_self _ _))]
      exact ih (fun j hj => h j (mem_insert_of_mem hj))
  let U := univ.filter (fun i => c i ≠ d i)
  have h : ∀ i ∈ U, ¬ Active T i := fun i hi ha => (mem_filter.mp hi).2 (e i ha)
  rw [← restrict U h c,← restrict U h d]
  have hh : (fun j => decide (j ∉ U) && c j) = fun j => decide (j ∉ U) && d j := by
    funext j
    by_cases he : c j = d j <;> simp [U,he]
  exact rank_congr T hh

/-- The number of rows in a one-axis flattening is at most its dimension. -/
theorem rank_axis_le (T : Tensor K n) (i : I) : (flat T (axis i)).rank ≤ n i := by
  let x : {j // axis i j = true} := ⟨i,by simp [axis]⟩
  let f : Side n (axis i) true → Fin (n i) := fun y => y x
  have hi : Function.Injective f := by
    intro a b e
    funext j
    have he : j = x := Subtype.ext (by simpa [axis,x] using j.2)
    subst j
    exact e
  exact (flat T (axis i)).rank_le_card_height.trans <| by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

noncomputable def activeAxes (T : Tensor K n) : Finset I := by
  classical
  exact univ.filter (Active T)

@[simp] theorem mem_active {i : I} : i ∈ activeAxes T ↔ Active T i := by
  classical
  simp [activeAxes]

/-- If one selected cut separates an active axis from all the others, it
controls its one-axis flattening independently of the cut orientation. -/
theorem isolated (hp : Pass X T) {i : I} (hi : Active T i) {a : H}
    (ha : ∀ j, Active T j → i ≠ j → X i a ≠ X j a) : (flat T (axis i)).rank ≤ 2 := by
  let c : I → Bool := fun j => X j a
  cases h : X i a
  · have h1 : ∀ j, Active T j → axis i j = !(c j) := by
      intro j hj
      by_cases e : j = i
      · simp [axis,c,e,h]
      have hn := ha j hj (Ne.symm e)
      cases he : X j a <;> simp [axis,e,c,he]; grind
    rw [rank_agree_active h1, rank_reverse (active_nonzero hi)]
    exact hp a
  have h1 : ∀ j, Active T j → axis i j = c j := by
    intro j hj
    by_cases e : j = i
    · simp [axis,c,e,h]
    have hn := ha j hj (Ne.symm e)
    cases he : X j a <;> simp [axis,e,c,he]; grind
  rw [rank_agree_active h1]
  exact hp a

theorem few_axis (hx : Function.Injective X) (ht : Triple n X)
    (hp : Pass X T) (hs : #(activeAxes T) ≤ 3) (i : I) : (flat T (axis i)).rank ≤ 2 := by
  by_cases hi : Active T i
  swap
  · unfold Active at hi
    omega
  by_cases hn : 3 ≤ n i
  swap
  · exact (rank_axis_le T i).trans (by omega)
  let S := (activeAxes T).erase i
  have hu : #S ≤ 2 := by
    rw [show S = _ from rfl,card_erase_of_mem (mem_active.mpr hi)]
    omega
  have near {j : I} (hj : Active T j) (ij : i ≠ j) : j ∈ S :=
    mem_erase.mpr ⟨ij.symm,mem_active.mpr hj⟩
  have hne {j : I} (hj : j ∈ S) : i ≠ j := (mem_erase.mp hj).1.symm
  rcases (show #S = 0 ∨ #S = 1 ∨ #S = 2 by omega) with h | h | h
  · have h1 : ∀ j, Active T j → axis i j = true := by
      intro j hj
      by_cases eq : i = j
      · simp [axis,eq]
      exact False.elim ((card_pos.mpr ⟨j,near hj eq⟩).ne' h)
    rw [rank_agree_active h1]
    exact (rank_constant T true).trans (by decide)
  · obtain ⟨j,e⟩ := card_eq_one.mp h
    obtain ⟨a,hij⟩ := Function.ne_iff.mp (hx.ne (hne (j := j) (by simp [e])))
    apply isolated hp hi (a := a)
    intro r hr ir
    have er : r = j := by simpa [e] using near hr ir
    rwa [er]
  obtain ⟨j,r,jr,e⟩ := card_eq_two.mp h
  obtain ⟨a,hij,hir⟩ := ht hn (hne (by simp [e])) (hne (by simp [e])) jr
  apply isolated hp hi (a := a)
  intro s hs is
  have es : s = j ∨ s = r := by simpa [e] using near hs is
  rcases es with rfl | rfl <;> assumption

/-- With at most three active axes, every cut reduces to a singleton
or constant cut, possibly after reversal. -/
theorem few_active (hx : Function.Injective X) (ht : Triple n X)
    (hp : Pass X T) (hs : #(activeAxes T) ≤ 3) (c : I → Bool) :
    (flat T c).rank ≤ 2 := by
  have small (d : I → Bool) (hd : #((activeAxes T).filter (fun i => d i)) ≤ 1) :
      (flat T d).rank ≤ 2 := by
    let S := (activeAxes T).filter (fun i => d i)
    rcases (show #S = 0 ∨ #S = 1 by unfold S; omega) with h | h
    · have h1 : ∀ j, Active T j → d j = false := by
        intro j hj
        by_contra! ne
        have hm : j ∈ S := mem_filter.mpr ⟨mem_active.mpr hj,by simpa using ne⟩
        exact (card_pos.mpr ⟨j,hm⟩).ne' h
      rw [rank_agree_active h1]
      exact (rank_constant T false).trans (by decide)
    obtain ⟨i,e⟩ := card_eq_one.mp h
    have h1 : ∀ j, Active T j → d j = axis i j := by
      intro j hj
      have h2 : j ∈ S ↔ j = i := by simp [e]
      simp [S,hj] at h2
      simp [axis,← h2]
    rw [rank_agree_active h1]
    exact few_axis hx ht hp hs i
  by_cases h : #((activeAxes T).filter (fun i => c i)) ≤ 1
  · exact small c h
  by_cases h0 : T = 0
  · subst T
    exact (show (flat (0 : Tensor K n) c).rank = 0 from Matrix.rank_zero).le.trans (by decide)
  rw [← rank_reverse h0 c]
  apply small
  have e := card_filter_add_card_filter_not (s := activeAxes T) (fun i => c i = true)
  simp at e ⊢
  omega

end TensorFlatteningTests.Sufficiency
