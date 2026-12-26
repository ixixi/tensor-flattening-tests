module

public import TensorFlatteningTests.Crossing
public import TensorFlatteningTests.PivotExistence
public import TensorFlatteningTests.Propagation

/-! Detection on all tensors, including a sharp test count for 64 axes. -/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency

theorem propagate {J K : Type*} [Fintype J] [DecidableEq J] [Field K]
    (F : Blocks J K) : Propagates F := by
  intro hab hbc ha hb hc hd
  exact propagate_of_pivot F (pivot_exists F hbc ha hd) hab hbc ha hb hc hd

variable {I H K : Type*} [Fintype I] [DecidableEq I] [Field K]
  {n : I → ℕ} {X : I → H → Bool}

theorem cross_rank (T : Tensor K n) (z : Index n) : CrossAt T :=
  cross_of_blocks T z propagate

/-- Crossing on the active axes gives the rank bound for all unions of blocks
when the tensor passes a list with the four-point property. -/
theorem cross_on_active {T : Tensor K n} (z : Index n)
    (hw : Four X) (hp : Pass X T) (c d : I → Bool)
    (hc : (flat T c).rank ≤ 2) (hd : (flat T d).rank ≤ 2)
    (he : ∀ u v : Bool, ∃ i, Active T i ∧ c i = u ∧ d i = v)
    (op : Bool → Bool → Bool) :
    (flat T (fun i => op (c i) (d i))).rank ≤ 2 := by
  apply cross_rank T z c d hc hd _ op
  intro u v
  obtain ⟨i,hi,ci,di⟩ := he u v
  obtain ⟨j,hj,cj,_⟩ := he (!u) v
  exact rank_active_cut hw hp hi hj (by simp [ci,di,cj])

/-- The four-point condition alone suffices on a passing tensor
with at least four active axes. -/
theorem four_active {T : Tensor K n} (z : Index n)
    (hw : Four X) (hp : Pass X T) (hj : 4 ≤ (activeAxes T).card)
    (c : I → Bool) : (flat T c).rank ≤ 2 :=
  many_active hw hp hj (cross_rank T z) c

theorem sufficient (h4 : 4 ≤ Fintype.card I) (z : Index n)
    (hw : Four X) (ht : Triple n X) : Detects K n X :=
  detects_of_blocks h4 z propagate hw ht

theorem detects_iff_four_triple (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    Detects K n X ↔ Four X ∧ Triple n X :=
  ⟨fun h => ⟨h.four hd,h.triple hd⟩, fun h => sufficient h4 (base hd) h.1 h.2⟩

theorem detects_iff_hits (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    Detects K n X ↔ Hits K n X :=
  (detects_iff_four_triple hd h4).trans (hits_iff X hd).symm

theorem detects_fifteen [Fintype H] (K : Type*) [Field K]
    (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) (hn : Fintype.card H = 15) :
    (∃ X : I → H → Bool, Detects K n X) ↔ Fintype.card I ≤ 64 := by
  simp_rw [detects_iff_hits hd h4]
  exact hits_fifteen K hd hn

/-- Replace every constant column by the same nonconstant one. -/
theorem nonconstant_tests (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I)
    (h : Detects K n X) :
    ∃ f : H → H, (∀ a, ∃ i j, X i (f a) ≠ X j (f a)) ∧
      (∀ a, (∃ i j, X i a ≠ X j a) → f a = a) ∧
      Detects K n (fun i a => X i (f a)) := by
  classical
  obtain ⟨w,t⟩ := (detects_iff_four_triple hd h4).mp h
  obtain ⟨i,_,j,_,ij⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset I).card by rw [Finset.card_univ]; omega)
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ((w.injective h4).ne ij)
  let f (a : H) := if ∃ x y, X x a ≠ X y a then a else b
  have keep (a : H) (ha : ∃ x y, X x a ≠ X y a) : f a = a := ite_eq_left ha
  refine ⟨f, ?_, keep, (detects_iff_four_triple hd h4).mpr ⟨?_,?_⟩⟩
  · intro a
    by_cases ha : ∃ x y, X x a ≠ X y a
    · rwa [keep a ha]
    exact ⟨i,j,by simpa only [f,ite_eq_right ha] using hb⟩
  · intro p q r s pq rs rp rq sp sq
    obtain ⟨a,ha,ha'⟩ := w pq rs rp rq sp sq
    refine ⟨a,?_⟩
    simp only [keep a ⟨p,q,ha⟩]
    exact ⟨ha,ha'⟩
  intro p q r hp pq pr qr
  obtain ⟨a,ha,ha'⟩ := t hp pq pr qr
  refine ⟨a,?_⟩
  simp only [keep a ⟨p,q,ha⟩]
  exact ⟨ha,ha'⟩

theorem nonconstant_fifteen [Fintype H] (K : Type*) [Field K]
    (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) (hn : Fintype.card H = 15) :
    (∃ X : I → H → Bool, Detects K n X ∧ ∀ a, ∃ i j, X i a ≠ X j a) ↔
      Fintype.card I ≤ 64 := by
  constructor
  · rintro ⟨X,h,_⟩
    exact (detects_fifteen K hd h4 hn).mp ⟨X,h⟩
  intro he
  obtain ⟨X,h⟩ := (detects_fifteen K hd h4 hn).mpr he
  obtain ⟨f,hf,_,hy⟩ := nonconstant_tests hd h4 h
  exact ⟨_,hy,hf⟩

/-- One list works simultaneously over every field and for every allowed
choice of dimensions. Replacing constant tests preserves strong separation. -/
theorem uniform_fifteen [Fintype H] (h4 : 4 ≤ Fintype.card I)
    (h64 : Fintype.card I ≤ 64) (hn : Fintype.card H = 15) :
    ∃ X : I → H → Bool, Strong X ∧ (∀ a, ∃ i j, X i a ≠ X j a) ∧
      ∀ (K : Type*) [Field K] (n : I → ℕ), (∀ i, 2 ≤ n i) → Detects K n X := by
  classical
  obtain ⟨X, hs⟩ := (fifteen_iff I H hn).2.mpr h64
  obtain ⟨i,_,j,_,ij⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset I).card by rw [Finset.card_univ]; omega)
  obtain ⟨b,hb,_⟩ := hs ij ij
  let f (a : H) := if ∃ x y, X x a ≠ X y a then a else b
  have keep (a : H) (ha : ∃ x y, X x a ≠ X y a) : f a = a := ite_eq_left ha
  have hy : Strong (fun i a => X i (f a)) := by
    intro p q r s pq rs
    obtain ⟨a,ha,ha'⟩ := hs pq rs
    refine ⟨a,?_⟩
    simp only [keep a ⟨p,q,ha⟩]
    exact ⟨ha,ha'⟩
  refine ⟨_, hy, ?_, ?_⟩
  · intro a
    by_cases ha : ∃ x y, X x a ≠ X y a
    · rwa [keep a ha]
    exact ⟨i,j,by simpa only [f,ite_eq_right ha] using hb⟩
  intro K _ n hd
  exact sufficient h4 (base hd) hy.four (fun _ _ _ _ ij ir _ => hy ij ir)

end TensorFlatteningTests.Sufficiency
