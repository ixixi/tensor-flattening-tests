module

public import TensorFlatteningTests.Five

/-! Exact test counts up to eight axes, including mixed dimensions. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

/-- The first g rows must permit separation at a common endpoint. -/
def displays {d : ℕ} (k g : ℕ) (v : Fin d → ℕ) : Prop :=
  let X := fun (i : Fin d) (a : Fin k) => (v i).testBit a
  Four X ∧ ∀ ⦃i j r : Fin d⦄, i.val < g → i ≠ j → i ≠ r → j ≠ r →
    ∃ a, X i a ≠ X j a ∧ X i a ≠ X r a

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem small_arrays :
    displays 2 0 ![0,1,2,3] ∧
    displays 3 4 ![0,3,5,6] ∧
    displays 4 0 ![0,3,5,10,12,15] ∧
    displays 5 4 ![3,12,21,26,0] ∧
    displays 5 2 ![21,26,0,3,12,15] ∧
    displays 6 8 ![0,21,38,51,56,45,30,11] := by
  unfold displays Four
  decide +kernel

variable {I H : Type*} [Fintype I] {X : I → H → Bool} {n : I → ℕ}

theorem marked_four [Fintype H] (hw : Four X) (ht : Triple n X) (hd : 4 ≤ Fintype.card I)
    {r : I} (hr : 3 ≤ n r) : 3 ≤ Fintype.card H := by
  classical
  by_contra! hk
  have full (j) (hj : j ≠ r) : diff X r j = univ := by
    have h := mixed_bound hw ht hd hj.symm
    rw [show extra (n r) = 1 by simp [extra,hr]] at h
    apply eq_univ_of_card
    have := card_le_univ (diff X r j)
    by_contra ne
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show #(diff X r j) ≤ 1 by omega)
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp
    (show 1 < #(univ.erase r) by simp; omega)
  apply (hw.injective hd).ne ne
  funext a
  have e : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z := by decide
  exact e (X r a) _ _ (mem_diff.mp (by rw [full i (mem_erase.mp hi).1]; simp))
    (mem_diff.mp (by rw [full j (mem_erase.mp hj).1]; simp))

/-- d is the number of axes, g the number of dimensions at least three. -/
def smallCount (d g : ℕ) : ℕ :=
  if d = 4 then if g = 0 then 2 else 3
  else if d ≤ 6 ∧ g = 0 then 4
  else if (d = 5 ∧ g ≤ 4) ∨ (d = 6 ∧ g ≤ 2) then 5
  else 6

theorem small_lower [Fintype H] (hw : Four X) (ht : Triple n X)
    (hd : 4 ≤ Fintype.card I) (hu : Fintype.card I ≤ 8) :
    smallCount (Fintype.card I) #(largeAxes n) ≤ Fintype.card H := by
  have h₀ := hw.log_lower hd
  have h₁ : 2 ≤ Fintype.card H := by
    have : 2 ≤ Nat.clog 2 (Fintype.card I) :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (show 2^1 < _ by omega)
    have := Nat.clog_pos (by decide : 1 < 2) (show 1 < Fintype.card I - 2 by omega)
    omega
  have h₂ : 5 ≤ Fintype.card I → 4 ≤ Fintype.card H := by
    intro hg
    have : 3 ≤ Nat.clog 2 (Fintype.card I) :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (show 2^2 < _ by omega)
    have : 2 ≤ Nat.clog 2 (Fintype.card I - 2) :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (show 2^1 < _ by omega)
    omega
  have h₃ (hg : 0 < #(largeAxes n)) :
      3 ≤ Fintype.card H ∧ (5 ≤ Fintype.card I → 5 ≤ Fintype.card H) := by
    obtain ⟨r,hr⟩ := card_pos.mp hg
    exact ⟨marked_four hw ht hd (mem_filter.mp hr).2,
      fun h => marked_five hw ht h (mem_filter.mp hr).2⟩
  unfold smallCount
  split
  · split
    · exact h₁
    exact (h₃ (by omega)).1
  split
  · exact h₂ (by omega)
  split
  · exact (h₃ (by omega)).2 (by omega)
  apply six_lower hw ht (by omega)
  by_cases h : Fintype.card I = 5
  · right; right
    have he := eq_univ_of_card _ (show #(largeAxes n) = Fintype.card I by
      have := card_le_univ (largeAxes n)
      omega)
    exact fun i => (mem_filter.mp (show i ∈ largeAxes n by rw [he]; simp)).2
  omega

variable [DecidableEq I] {K : Type*} [Field K]

theorem displays.suffices {d k g : ℕ} {v : Fin d → ℕ} (h : displays k g v)
    (h4 : 4 ≤ Fintype.card I) (hd : Fintype.card I ≤ d) (hg : #(largeAxes n) ≤ g)
    (hgd : g ≤ d) (hn : ∀ i, 2 ≤ n i) : k ∈ Lengths K n := by
  let B : Finset (Fin d) := univ.filter (fun a => a.val < g)
  have hc : g ≤ #B := by
    let f (i : Fin g) : B := ⟨Fin.castLE hgd i,mem_filter.mpr ⟨mem_univ _,i.isLt⟩⟩
    have hi : Function.Injective f := fun _ _ he => Fin.ext (congrArg (fun i : B => i.1.val) he)
    simpa using Fintype.card_le_of_injective f hi
  obtain ⟨e,he⟩ := embed_marked (largeAxes n) B (hg.trans hc) (by simpa)
  apply (lengths_iff hn h4).mpr
  exact ⟨_, h.1.restrict e, fun i _ _ hi ij ir jr =>
    h.2 (i := e i) (mem_filter.mp (he i (mem_filter.mpr ⟨mem_univ _,hi⟩))).2
      (e.injective.ne ij) (e.injective.ne ir) (e.injective.ne jr)⟩

theorem small_minimum (K : Type*) [Field K] (hn : ∀ i, 2 ≤ n i)
    (hd : 4 ≤ Fintype.card I) (hu : Fintype.card I ≤ 8) :
    IsLeast (Lengths K n) (smallCount (Fintype.card I) #(largeAxes n)) := by
  refine ⟨?_,?_⟩
  · obtain ⟨a,b,c,d,e,f⟩ := small_arrays
    have := card_le_univ (largeAxes n)
    unfold smallCount
    split
    · split
      · exact a.suffices hd (by omega) (by omega) (by decide) hn
      exact b.suffices hd (by omega) (by omega) (by decide) hn
    split
    · exact c.suffices hd (by omega) (by omega) (by decide) hn
    split
    · by_cases h : Fintype.card I = 5
      · exact d.suffices hd (by omega) (by omega) (by decide) hn
      exact e.suffices hd (by omega) (by omega) (by decide) hn
    exact f.suffices hd (by omega) (by omega) (by decide) hn
  intro k hk
  obtain ⟨_,hw,ht⟩ := (lengths_iff hn hd).mp hk
  simpa using small_lower hw ht hd hu

end TensorFlatteningTests
