module

public import TensorFlatteningTests.Capacity

/-! Two shortenings of a binary (16, 256, 6) code.
A row is packed with column zero in the least significant bit. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

def bitWeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + bitWeight n (x / 2)

theorem bitWeight_sum (n x : ℕ) :
    bitWeight n x = ∑ k : Fin n, if x.testBit k.val then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [bitWeight]
  | succ n ih =>
    rw [bitWeight, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq]
    congr 1
    split <;> omega

theorem packed_distance {I : Type*} {n : ℕ} (f : I → ℕ) (i j : I) :
    #(diff (fun a (k : Fin n) => (f a).testBit k.val) i j) =
      bitWeight n (f i ^^^ f j) := by
  rw [diff, card_filter, bitWeight_sum]
  apply sum_congr rfl
  intro k _
  rw [Nat.testBit_xor]
  cases (f i).testBit k.val <;> cases (f j).testBit k.val <;> decide

def affineMasks : Fin 32 → ℕ :=
  ![0, 52428, 61680, 15420, 65280, 13260, 4080, 49980,
    43690, 26214, 23130, 38550, 21930, 39270, 42330, 27030,
    65535, 13107, 3855, 50115, 255, 52275, 61455, 15555,
    21845, 39321, 42405, 26985, 43605, 26265, 23205, 38505]

def quadraticMasks : Fin 8 → ℕ := ![0, 27328, 50848, 9448, 29224, 47176, 7816, 23648]

def packedRow (i : Fin 32 × Fin 8) : ℕ := affineMasks i.1 ^^^ quadraticMasks i.2

def code16 (i : Fin 32 × Fin 8) (k : Fin 16) : Bool := (packedRow i).testBit k.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem affine_xor : ∀ a b : Fin 32,
    affineMasks a ^^^ affineMasks b = affineMasks (a ^^^ b) ∧
    (a ^^^ b = 0 ↔ a = b) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mask_weight : ∀ (a : Fin 32) (b c : Fin 8), a ≠ 0 ∨ b ≠ c →
    6 ≤ bitWeight 16 (affineMasks a ^^^ (quadraticMasks b ^^^ quadraticMasks c)) := by
  decide +kernel

theorem code16_distance (i j : Fin 32 × Fin 8) (h : i ≠ j) : 6 ≤ #(diff code16 i j) := by
  unfold code16
  rw [packed_distance]
  have swap (a b c d : ℕ) : a ^^^ b ^^^ (c ^^^ d) = a ^^^ c ^^^ (b ^^^ d) := by
    rw [← Nat.xor_assoc, Nat.xor_assoc a, Nat.xor_comm b c, ← Nat.xor_assoc, Nat.xor_assoc]
  unfold packedRow
  rw [swap, (affine_xor i.1 j.1).1]
  apply mask_weight
  exact or_iff_not_imp_left.mpr fun e f => h (Prod.ext ((affine_xor _ _).2.mp (not_not.mp e)) f)

theorem affine_generators : ∀ a : Fin 32,
    affineMasks a =
      (if a.val.testBit 0 then 52428 else 0) ^^^
      (if a.val.testBit 1 then 61680 else 0) ^^^
      (if a.val.testBit 2 then 65280 else 0) ^^^
      (if a.val.testBit 3 then 43690 else 0) ^^^
      (if a.val.testBit 4 then 65535 else 0) := by decide +kernel

def code15 (i : Fin 16 × Fin 8) (k : Fin 15) : Bool :=
  code16 (i.1.castLE (by decide), i.2) k.succ

def code14 (i : Fin 8 × Fin 8) (k : Fin 14) : Bool :=
  code15 (i.1.castLE (by decide), i.2) k.succ

def select65 (i : Fin 65) : Fin 16 × Fin 8 :=
  (⟨i.val / 8, by omega⟩, ⟨i.val % 8, by omega⟩)

def code65 : Fin 65 → Fin 15 → Bool := code15 ∘ select65

set_option maxRecDepth 4096 in
theorem shortening :
    (∀ i, code16 i 0 = false ↔ i.1.val < 16) ∧
    (∀ i, code15 i 0 = false ↔ i.1.val < 8) := by decide +kernel

theorem tail_distance {I : Type*} {n : ℕ} (X : I → Fin (n+1) → Bool) {i j : I}
    (h : X i 0 = X j 0) :
    #(diff (fun r (k : Fin n) => X r k.succ) i j) = #(diff X i j) := by
  simp only [diff, card_filter]
  rw [Fin.sum_univ_succ (n := n)]
  simp [h]

theorem code15_distance (i j : Fin 16 × Fin 8) (h : i ≠ j) :
    6 ≤ #(diff code15 i j) := by
  let f (r : Fin 16 × Fin 8) : Fin 32 × Fin 8 := (r.1.castLE (by decide), r.2)
  have hz (r) : code16 (f r) 0 = false := (shortening.1 _).mpr r.1.isLt
  have ne : f i ≠ f j := by
    intro e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    have hv := congrArg Fin.val h₁
    exact h (Prod.ext (Fin.ext hv) h₂)
  exact (tail_distance code16 ((hz i).trans (hz j).symm)).symm ▸ code16_distance _ _ ne

theorem code14_distance (i j : Fin 8 × Fin 8) (h : i ≠ j) :
    6 ≤ #(diff code14 i j) := by
  let f (r : Fin 8 × Fin 8) : Fin 16 × Fin 8 := (r.1.castLE (by decide), r.2)
  have hz (r) : code15 (f r) 0 = false := (shortening.2 _).mpr r.1.isLt
  have ne : f i ≠ f j := by
    intro e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    have hv := congrArg Fin.val h₁
    exact h (Prod.ext (Fin.ext hv) h₂)
  exact (tail_distance code15 ((hz i).trans (hz j).symm)).symm ▸ code15_distance _ _ ne

theorem code65_distance (i j : Fin 65) (h : i ≠ j) : 6 ≤ #(diff code65 i j) := by
  apply code15_distance (select65 i) (select65 j)
  intro e
  have e₁ := congrArg (fun p => p.1.val) e
  have e₂ := congrArg (fun p => p.2.val) e
  simp only [select65] at e₁ e₂
  omega

set_option maxRecDepth 4096 in
theorem six_attained :
    #(diff code16 (0,0) (0,1)) = 6 ∧ #(diff code15 (0,0) (0,1)) = 6 ∧
    #(diff code14 (0,0) (0,1)) = 6 ∧ #(diff code65 0 1) = 6 := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem short_nonlinear :
    (∀ i, ∃ k, code14 i k ≠ (code14 (0,1) k ^^ code14 (0,2) k)) ∧
    (∀ i, ∃ k, code65 i k ≠ (code65 1 k ^^ code65 2 k)) := by decide +kernel

theorem short14_profile (i : Fin 8 × Fin 8) :
    #{j | #(diff code14 i j) = 6} = 42 ∧ #{j | #(diff code14 i j) = 8} = 7 ∧
    #{j | #(diff code14 i j) = 10} = 14 :=
  distribution code14 (by simp) (by simp) code14_distance i

theorem short_missed :
    (∀ k, code14 (0,0) k = code14 (0,1) k ∨ code14 (0,2) k = code14 (6,7) k) ∧
    (∀ k, code65 0 k = code65 1 k ∨ code65 2 k = code65 55 k) := by decide +kernel

theorem short_fail : ¬Four code14 ∧ ¬Four code65 := by
  constructor
  · intro h
    obtain ⟨k, e, f⟩ := @h (0,0) (0,1) (0,2) (6,7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (short_missed.1 k).elim e f
  · intro h
    obtain ⟨k, e, f⟩ := @h 0 1 2 55
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (short_missed.2 k).elim e f

end TensorFlatteningTests
