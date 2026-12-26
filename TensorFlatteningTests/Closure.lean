module

public import TensorFlatteningTests.Cuts
public import TensorFlatteningTests.Separation

/-!
Generating all cuts by crossing pairs of cuts. The proof uses neither
the graph of cuts nor a normal form for a tensor on many axes.
-/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency
open Finset

variable {J H : Type*} {X : J → H → Bool} {G : (J → Bool) → Prop}

/-- Boolean closure is required only when all four cells occur. -/
def CrossingClosed (G : (J → Bool) → Prop) : Prop :=
  ∀ c d, G c → G d → (∀ u v : Bool, ∃ i, c i = u ∧ d i = v) →
    ∀ op : Bool → Bool → Bool, G (fun i => op (c i) (d i))

/-- A common included point and a common excluded point suffice for
intersection and union. Noncrossing sides with these points are nested. -/
theorem anchored (hc : CrossingClosed G) {c d : J → Bool} (hg : G c) (hh : G d)
    {x u : J} (cx : c x = true) (dx : d x = true)
    (cu : c u = false) (du : d u = false) :
    G (fun i => c i && d i) ∧ G (fun i => c i || d i) := by
  by_cases h : ∃ y, c y = true ∧ d y = false
  swap
  · push Not at h
    have h1 : (fun i => c i && d i) = c := by
      funext i
      cases hi : c i <;> simp; grind
    have h2 : (fun i => c i || d i) = d := by
      funext i
      cases hi : c i <;> simp; grind
    rw [h1,h2]
    exact ⟨hg,hh⟩
  by_cases k : ∃ y, c y = false ∧ d y = true
  swap
  · push Not at k
    have h1 : (fun i => c i && d i) = d := by
      funext i
      cases hi : d i <;> simp; grind
    have h2 : (fun i => c i || d i) = c := by
      funext i
      cases hi : d i <;> simp; grind
    rw [h1,h2]
    exact ⟨hh,hg⟩
  have hcr : ∀ a b : Bool, ∃ i, c i = a ∧ d i = b := by
    rintro (_|_) (_|_)
    · exact ⟨u,cu,du⟩
    · exact k
    · exact h
    · exact ⟨x,cx,dx⟩
  exact ⟨hc c d hg hh hcr Bool.and, hc c d hg hh hcr Bool.or⟩

/-- Two pair-separating tests suffice to obtain a prescribed 2+2 split
on four distinct points after closure under crossing. -/
theorem quartet (hw : Four X)
    (ht : ∀ a, G (fun i => X i a)) (hf : ∀ c, G c → G (fun i => !(c i)))
    (hc : CrossingClosed G) {x y z u : J}
    (xy : x ≠ y) (xz : x ≠ z) (xu : x ≠ u)
    (yz : y ≠ z) (yu : y ≠ u) (zu : z ≠ u) :
    ∃ c, G c ∧ c x = true ∧ c y = true ∧ c z = false ∧ c u = false := by
  have orient (a : H) : G (fun i => X i a == X x a) := by
    cases X x a
    · simpa using hf _ (ht a)
    simpa using ht a
  obtain ⟨a,ax,ay⟩ := hw xz yu xy.symm yz xu.symm zu.symm
  obtain ⟨b,bx,by'⟩ := hw xu yz xy.symm yu xz.symm zu
  let c := fun i => X i a == X x a
  let d := fun i => X i b == X x b
  have h1 : G c := orient a
  have h2 : G d := orient b
  have cx : c x = true := by simp [c]
  have dx : d x = true := by simp [d]
  have cz : c z = false := by simp [c,Ne.symm ax]
  have du : d u = false := by simp [d,Ne.symm bx]
  have neq : ∀ r s t : Bool, r ≠ s → (r == t) ≠ (s == t) := by decide
  have cyu : c y ≠ c u := neq _ _ _ ay
  have dyz : d y ≠ d z := neq _ _ _ by'
  by_cases cy : c y = true
  · exact ⟨c,h1,cx,cy,cz,by grind⟩
  by_cases dy : d y = true
  · exact ⟨d,h2,dx,dy,by grind,du⟩
  have hcr : ∀ e f : Bool, ∃ i, c i = e ∧ d i = f := by
    rintro (_|_) (_|_)
    · exact ⟨y,by grind⟩
    · exact ⟨z,by grind⟩
    · exact ⟨u,by grind⟩
    · exact ⟨x,cx,dx⟩
  exact ⟨_,hc c d h1 h2 hcr (fun e f => e == f), by grind, by grind, by grind, by grind⟩

variable [Fintype J] [DecidableEq J]

/-- Isolate exactly two points by intersections with a fixed outside point. -/
theorem pair_cut (hw : Four X) (hj : 4 ≤ Fintype.card J)
    (ht : ∀ a, G (fun i => X i a)) (hf : ∀ c, G c → G (fun i => !(c i)))
    (hc : CrossingClosed G) {x y : J} (xy : x ≠ y) :
    G (fun i => decide (i = x ∨ i = y)) := by
  have h : 1 < #(univ \ {x,y}) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair xy]
    omega
  obtain ⟨z,hz,u,hu,zu⟩ := one_lt_card.mp h
  simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton,not_or,true_and] at hz hu
  have sep (U : Finset J) : ∃ c, G c ∧ c x = true ∧ c y = true ∧ c u = false ∧
      ∀ j ∈ U, j ≠ x → j ≠ y → c j = false := by
    induction U using Finset.induction_on with
    | empty =>
      obtain ⟨c,hg,cx,cy,_,cu⟩ := quartet hw ht hf hc xy (Ne.symm hz.1) (Ne.symm hu.1) (Ne.symm hz.2) (Ne.symm hu.2) zu
      exact ⟨c,hg,cx,cy,cu,by simp⟩
    | @insert j U _ ih =>
      obtain ⟨c,hg,cx,cy,cu,hcU⟩ := ih
      by_cases h : j = x ∨ j = y ∨ j = u
      · refine ⟨c,hg,cx,cy,cu,?_⟩
        intro i hi ix iy
        rcases mem_insert.mp hi with rfl | hi
        · grind
        exact hcU i hi ix iy
      obtain ⟨d,hh,dx,dy,dj,du⟩ := quartet hw ht hf hc (z := j) (u := u) xy (by grind) (Ne.symm hu.1)
        (by grind) (Ne.symm hu.2) (by grind)
      refine ⟨_,(anchored hc hg hh cx dx cu du).1,by simp [cx,dx],by simp [cy,dy],
        by simp [cu],?_⟩
      intro i hi ix iy
      rcases mem_insert.mp hi with rfl | hi
      · simp [dj]
      simp [hcU i hi ix iy]
  obtain ⟨c,hg,cx,cy,_,hU⟩ := sep univ
  have e : c = (fun i => decide (i = x ∨ i = y)) := by
    funext i
    by_cases ix : i = x
    · simp [ix,cx]
    by_cases iy : i = y
    · simp [iy,cy]
    simp [hU i (mem_univ _) ix iy,ix,iy]
  rwa [← e]

omit [DecidableEq J] in
/-- A four-point separating family generates every binary cut, using
only reversal and Boolean combinations of crossing cuts. -/
theorem all_cuts (hw : Four X) (hj : 4 ≤ Fintype.card J) (G : (J → Bool) → Prop)
    (ht : ∀ a, G (fun i => X i a))
    (hk : ∀ b, G (fun _ => b))
    (hf : ∀ c, G c → G (fun i => !(c i)))
    (hc : CrossingClosed G) :
    ∀ c, G c := by
  classical
  intro c
  by_cases hx : ∃ x, c x = true
  swap
  · have e : c = (fun _ => false) := by
      funext i
      cases hi : c i
      · rfl
      exact False.elim (hx ⟨i,hi⟩)
    rw [e]
    exact hk false
  obtain ⟨x,cx⟩ := hx
  by_cases hu : ∃ u, c u = false
  swap
  · have e : c = (fun _ => true) := by
      funext i
      cases hi : c i
      · exact False.elim (hu ⟨i,hi⟩)
      rfl
    rw [e]
    exact hk true
  obtain ⟨u,cu⟩ := hu
  have xu : x ≠ u := by grind
  let d (U : Finset J) (i : J) := decide (i = x ∨ i ∈ U ∧ c i = true)
  have point : G (d ∅) := by
    have h : 1 < #(univ \ {x,u}) := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair xu]
      omega
    obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp h
    simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton,not_or,true_and] at hy hz
    have he := (anchored hc (x := x) (u := u)
      (pair_cut hw hj ht hf hc (Ne.symm hy.1)) (pair_cut hw hj ht hf hc (Ne.symm hz.1))
      (by simp) (by simp) (by simp [Ne.symm xu,Ne.symm hy.2])
      (by simp [Ne.symm xu,Ne.symm hz.2])).1
    convert he using 1
    funext i
    by_cases ix : i = x
    · simp [d,ix]
    by_cases iy : i = y
    · simp [d,iy,hy.1,yz]
    simp [d,ix,iy]
  have grow (U : Finset J) : G (d U) := by
    induction U using Finset.induction_on with
    | empty => exact point
    | @insert y U _ ih =>
      by_cases he : y = x ∨ c y = false
      · have hh : d (insert y U) = d U := by
          funext i
          by_cases iy : i = y
          · rcases he with h | h <;> simp [d,iy,h]
          simp [d,iy]
        rwa [hh]
      have xy : x ≠ y := by grind
      have cy : c y = true := by grind
      have uy : u ≠ y := by grind
      have he' := (anchored hc (x := x) (u := u) ih (pair_cut hw hj ht hf hc xy)
        (by simp [d]) (by simp) (by simp [d,cu,Ne.symm xu]) (by simp [Ne.symm xu,uy])).2
      convert he' using 1
      funext i
      by_cases iy : i = y
      · simp [d,iy,cy]
      by_cases ix : i = x <;> simp [d,iy,ix]
  have he : d univ = c := by
    funext i
    by_cases ix : i = x <;> simp [d,ix,cx]
  exact he ▸ grow univ

end TensorFlatteningTests.Sufficiency
