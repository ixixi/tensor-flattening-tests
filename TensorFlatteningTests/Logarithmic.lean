module

public import TensorFlatteningTests.Complete
public import TensorFlatteningTests.Parity
public import Mathlib.Data.Nat.Log

/-! Uniform bounds for the least number of flattening tests. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset Sufficiency

variable {I H : Type*} [Fintype I] {X : I → H → Bool}

/-- Delete any t columns when all distances exceed t. -/
theorem puncture [Fintype H] (hd : 2 ≤ Fintype.card I) {t : ℕ}
    (h : ∀ i j, i ≠ j → t < #(diff X i j)) :
    Nat.clog 2 (Fintype.card I) + t ≤ Fintype.card H := by
  classical
  obtain ⟨i,_,j,_,ij⟩ := one_lt_card.mp (show 1 < #(univ : Finset I) by simpa)
  obtain ⟨E,_,he⟩ := exists_subset_card_eq (h i j ij).le
  have hin : Fintype.card I ≤ 2 ^ #(Eᶜ) := by
    rw [← card_univ]
    apply projection_bound X
    intro r _ s _ eq
    by_contra rs
    have hs : diff X r s ⊆ E := by
      intro a ha
      by_contra hn
      exact mem_diff.mp ha (eq a (mem_compl.mpr hn))
    exact (h r s rs).not_ge ((card_le_card hs).trans_eq he)
  have := Nat.clog_le_of_le_pow hin
  have := card_le_univ E
  rw [card_compl] at *
  omega

theorem Four.log_lower [Fintype H] (hw : Four X) (h4 : 4 ≤ Fintype.card I) :
    Nat.clog 2 (Fintype.card I) + Nat.clog 2 (Fintype.card I - 2) - 1 ≤ Fintype.card H := by
  have hp := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < Fintype.card I - 2)
  have := puncture (X := X) (by omega) (t := Nat.clog 2 (Fintype.card I - 2) - 1)
    (fun _ _ ij => by have := Nat.clog_le_of_le_pow (hw.bound ij); omega)
  omega

theorem Strong.log_lower [Fintype H] (hs : Strong X) (h4 : 4 ≤ Fintype.card I) :
    2 * Nat.clog 2 (Fintype.card I) - 1 ≤ Fintype.card H := by
  have hp := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < Fintype.card I)
  have := puncture (X := X) (by omega) (t := Nat.clog 2 (Fintype.card I) - 1)
    (fun _ _ ij => by have := Nat.clog_le_of_le_pow (hs.bound ij); omega)
  omega

variable [DecidableEq I] {K : Type*} [Field K] {n : I → ℕ}

/-- Single-tensor form of the criterion. -/
theorem test_iff (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    (∀ T : Tensor K n, Pass X T → ∀ c, (flat T c).rank ≤ 2) ↔ Four X ∧ Triple n X :=
  detects_iff.symm.trans (detects_iff_four_triple hd h4)

/-- Equality of the two loci is a set-theoretic condition. -/
theorem locus_iff (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    {T : Tensor K n | Pass X T} = {T | ∀ c, (flat T c).rank ≤ 2} ↔ Four X ∧ Triple n X := by
  rw [← test_iff (K := K) hd h4, Set.ext_iff]
  exact ⟨fun h T => (h T).mp, fun h T => ⟨h T, fun g a => g _⟩⟩

/-- The length spectrum with constant cuts excluded and repetitions allowed. -/
def Lengths (K : Type*) [Field K] (n : I → ℕ) : Set ℕ :=
  {k | ∃ X : I → Fin k → Bool, Detects K n X ∧ ∀ a, ∃ i j, X i a ≠ X j a}

theorem lengths_iff {k : ℕ} (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    k ∈ Lengths K n ↔ ∃ X : I → Fin k → Bool, Four X ∧ Triple n X := by
  constructor
  · rintro ⟨X,h,_⟩
    exact ⟨X,(detects_iff_four_triple hd h4).mp h⟩
  rintro ⟨X,hw,ht⟩
  obtain ⟨f,hf,_,hy⟩ := nonconstant_tests hd h4 (sufficient (K := K) h4 (base hd) hw ht)
  exact ⟨_,hy,hf⟩

theorem uniform_strong (h4 : 4 ≤ Fintype.card I) (hs : Strong X) :
    ∃ Y : I → H → Bool, Strong Y ∧ (∀ a, ∃ i j, Y i a ≠ Y j a) ∧
      ∀ (K : Type*) [Field K] (n : I → ℕ), (∀ i, 2 ≤ n i) → Detects K n Y := by
  obtain ⟨f,hf,keep,_⟩ := nonconstant_tests (n := fun _ : I => 2) (fun _ => le_rfl) h4
    (sufficient (K := ℚ) h4 (fun _ => 0) hs.four (fun _ _ _ _ ij ir _ => hs ij ir))
  have hy : Strong (fun i a => X i (f a)) := by
    intro i j r s ij rs
    obtain ⟨a,ha,hb⟩ := hs ij rs
    exact ⟨a, by simpa only [keep a ⟨i,j,ha⟩] using And.intro ha hb⟩
  exact ⟨_,hy,hf,fun _ _ _ hd => sufficient h4 (base hd) hy.four
    (fun _ _ _ _ ij ir _ => hy ij ir)⟩

theorem uniform_logarithmic (h4 : 4 ≤ Fintype.card I) :
    ∃ X : I → Fin (5 * Nat.clog 2 (Fintype.card I) - 2) → Bool, Strong X ∧
      (∀ a, ∃ i j, X i a ≠ X j a) ∧
      ∀ (K : Type*) [Field K] (n : I → ℕ), (∀ i, 2 ≤ n i) → Detects K n X := by
  have hm : 2 ≤ Nat.clog 2 (Fintype.card I) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (show 2^1 < Fintype.card I by omega)
  obtain ⟨X,hx⟩ := parity_strong hm (Nat.le_pow_clog (by decide : 1 < 2) _) (five_bits hm)
  exact uniform_strong h4 hx

theorem minimum_bounds (K : Type*) [Field K]
    (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    ∃ k, IsLeast (Lengths K n) k ∧
      Nat.clog 2 (Fintype.card I) + Nat.clog 2 (Fintype.card I - 2) - 1 ≤ k ∧
      k ≤ 5 * Nat.clog 2 (Fintype.card I) - 2 := by
  classical
  obtain ⟨X,_,hx,hu⟩ := uniform_logarithmic h4
  have h : 5 * Nat.clog 2 (Fintype.card I) - 2 ∈ Lengths K n := ⟨X,hu K n hd,hx⟩
  have he : ∃ k, k ∈ Lengths K n := ⟨_,h⟩
  have hm := Nat.find_spec he
  obtain ⟨Y,hw,_⟩ := (lengths_iff hd h4).mp hm
  exact ⟨Nat.find he,⟨hm, fun _ g => Nat.find_min' he g⟩,
    by simpa using hw.log_lower h4, Nat.find_min' he h⟩

end TensorFlatteningTests
