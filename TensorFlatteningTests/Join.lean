module

public import TensorFlatteningTests.Active
public import TensorFlatteningTests.Closure

/-!
Here we isolate the use of the four-block condition, proved in Complete.
The arguments for inactive axes and for generation of cuts are unconditional.
-/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency
open Finset

variable {I H K : Type*} [Field K] [Fintype I] [DecidableEq I]
    {n : I → ℕ} {T : Tensor K n} {X : I → H → Bool}

/-- Four-block propagation for this particular tensor. -/
def CrossAt (T : Tensor K n) : Prop :=
  ∀ c d : I → Bool, (flat T c).rank ≤ 2 → (flat T d).rank ≤ 2 →
    (∀ u v : Bool, 2 ≤ (flat T (fun i => (c i == u) && (d i == v))).rank) →
    ∀ op : Bool → Bool → Bool, (flat T (fun i => op (c i) (d i))).rank ≤ 2

/-- Reduction to a crossing problem for tensors with at least four active axes.
No lower bound on any individual dimension is needed here. -/
theorem many_active (hw : Four X) (hp : Pass X T)
    (hj : 4 ≤ #(activeAxes T)) (hx : CrossAt T) (c : I → Bool) :
    (flat T c).rank ≤ 2 := by
  let J := ↥(activeAxes T)
  let e : J ↪ I := ⟨fun i => i.1, fun _ _ h => Subtype.ext h⟩
  have active (i : J) : Active T (e i) := mem_active.mp i.2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(activeAxes T) by omega)
  have h0 := active_nonzero (mem_active.mp hi)
  let G : (J → Bool) → Prop := fun b => ∃ d : I → Bool,
    (∀ i : J, d (e i) = b i) ∧ (flat T d).rank ≤ 2
  have ht (a : H) : G (fun i => X (e i) a) := ⟨_,fun _ => rfl, hp a⟩
  have hk (b : Bool) : G (fun _ => b) :=
    ⟨_,fun _ => rfl, (rank_constant T b).trans (by decide)⟩
  have hf : ∀ b, G b → G (fun i => !(b i)) := by
    rintro b ⟨d,hd,hr⟩
    exact ⟨fun j => !(d j),fun j => by simp [hd j],by rwa [rank_reverse h0]⟩
  have hc : CrossingClosed G := by
    rintro b b' ⟨d,ed,rd⟩ ⟨f,ef,rf⟩ he op
    have hn (u v : Bool) : 2 ≤ (flat T (fun l => (d l == u) && (f l == v))).rank := by
      obtain ⟨j,hj,hj'⟩ := he u v
      obtain ⟨k,hk,_⟩ := he (!u) v
      exact rank_active_cut hw hp (active j) (active k)
        (by simp [ed,ef,hj,hj',hk])
    exact ⟨_,fun j => by simp [ed j,ef j],hx d f rd rf hn op⟩
  have hd : 4 ≤ Fintype.card J := by simpa [J] using hj
  obtain ⟨b,hb,hr⟩ := all_cuts (hw.restrict e) hd G ht hk hf hc (fun j => c (e j))
  have eq : ∀ i, Active T i → b i = c i := fun j h => hb ⟨j,mem_active.mpr h⟩
  rwa [← rank_agree_active eq]

/-- A failing tensor has two rank-at-most-two flattenings whose four
intersection blocks all have rank at least two and whose Boolean closure
contains a failing cut. -/
theorem crossing_obstruction (h4 : 4 ≤ Fintype.card I) (hw : Four X) (ht : Triple n X)
    (hp : Pass X T) {c : I → Bool} (hfail : 2 < (flat T c).rank) :
    4 ≤ #(activeAxes T) ∧ ¬ CrossAt T := by
  have hs : 4 ≤ #(activeAxes T) := by
    by_contra! he
    exact (not_le.mpr hfail) (few_active (hw.injective h4) ht hp (by omega) c)
  exact ⟨hs, fun hx => (not_le.mpr hfail) (many_active hw hp hs hx c)⟩

/-- Conditional bridge from four-block propagation to the universal test. -/
theorem assemble (h4 : 4 ≤ Fintype.card I) (hw : Four X) (ht : Triple n X)
    (cross : ∀ T : Tensor K n, CrossAt T) : Detects K n X := by
  apply detects_iff.mpr
  intro T hp c
  by_contra! h
  exact (crossing_obstruction h4 hw ht hp h).2 (cross T)

end TensorFlatteningTests.Sufficiency
