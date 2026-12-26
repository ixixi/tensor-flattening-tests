module

public import TensorFlatteningTests.Shortening

/-! Distance-only bounds for comparison with four-point tests. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

theorem certificate_factors (t : ℕ) :
    let z : ℤ := 15 - 2 * t
    (Even t → certificate t + 216 = (z + 1) * (z + 5) * (z + 9)) ∧
    (Odd t → certificate t + 216 = (z - 1) * (z + 7) * (z + 9)) := by
  dsimp [certificate]
  constructor
  · intro h
    rw [h.neg_one_pow]
    ring
  intro h
  rw [h.neg_one_pow]
  ring

theorem test14_factors (t : ℕ) :
    let z : ℤ := 14 - 2 * t
    (Even t → test14 t + 1920 = 32 * (z - 2) * (z + 2) * (z + 6)) ∧
    (Odd t → test14 t + 1920 = 18 * z ^ 3 + 192 * z ^ 2 + 290 * z - 768) := by
  dsimp [test14]
  constructor
  · intro h
    rw [h.neg_one_pow]
    ring
  intro h
  rw [h.neg_one_pow]
  ring

variable {I H : Type*} [Fintype I] [Fintype H]

theorem distance14_max (X : I → H → Bool) (hn : Fintype.card H = 14)
    (hm : ∀ i j, i ≠ j → 6 ≤ #(diff X i j)) : Fintype.card I ≤ 64 := by
  classical
  have hpos : 0 ≤ ∑ i, ∑ j, test14 #(diff X i j) := by
    have he (i j : I) : test14 #(diff X i j) =
        81 * dot X i j + 192 * (dot X i j ^ 2 - (Fintype.card H : ℤ)) + 25 * dot X i j ^ 3 +
        7 * ((-1) ^ #(diff X i j) * (dot X i j ^ 3 -
        (3 * (Fintype.card H : ℤ) - 2) * dot X i j)) + 71 * (dot X i j * (-1) ^ #(diff X i j)) := by
      simp [dot_eq, hn, test14]
    simp_rw [he]
    simp only [sum_add_distrib, ← mul_sum]
    have h1 := (psd_dot X).total
    have h2 := (psd_square X).total
    have h3 := (psd_cube X).total
    have h4 := ((psd_distinct X).parity_mul X).total
    have h5 := ((psd_parity X).dot_mul X).total
    omega
  have upper (i j : I) : test14 #(diff X i j) ≤ (if i = j then 122880 else 0) - 1920 := by
    by_cases h : i = j
    · simp [h,test14_zero]
    rw [ite_eq_right h,zero_sub]
    have check : ∀ a : Fin 15, 6 ≤ a.val → test14 a.val ≤ -1920 := by decide +kernel
    exact check ⟨#(diff X i j),by have := card_le_univ (diff X i j); omega⟩ (hm i j h)
  have hh := hpos.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => upper i j)
  simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul] at hh
  by_contra! hl
  have hp : (0 : ℤ) < Fintype.card I := by omega
  nlinarith

theorem distance_max (k : ℕ) (X : I → Fin (14 + k) → Bool)
    (hm : ∀ i j, i ≠ j → 6 ≤ #(diff X i j)) :
    Fintype.card I ≤ 64 * 2 ^ k := by
  induction k generalizing I with
  | zero => simpa using distance14_max X (by simp) hm
  | succ k ih =>
    have part (b : Bool) : Fintype.card {i // X i 0 = b} ≤ 64 * 2 ^ k := by
      apply ih (fun i l => X i.val l.succ)
      intro i j ne
      exact (tail_distance X (i.property.trans j.property.symm)).symm ▸
        hm i.val j.val (fun h => ne (Subtype.ext h))
    have h0 := part false
    have h1 := part true
    rw [Fintype.card_subtype] at h0 h1
    have h := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => X i 0 = true)
    simp only [Bool.not_eq_true,card_univ] at h
    rw [pow_succ,← mul_assoc]
    omega

theorem distance_sharp :
    Fintype.card (Fin 8 × Fin 8) = 64 ∧ Fintype.card (Fin 16 × Fin 8) = 128 ∧
    Fintype.card (Fin 32 × Fin 8) = 256 ∧
    64 * 2 ^ 0 = (64 : ℕ) ∧ 64 * 2 ^ 1 = (128 : ℕ) ∧ 64 * 2 ^ 2 = (256 : ℕ) := by
  simp

/-- Binary Krawtchouk polynomials in the usual binomial normalization. -/
def binaryK (k t r : ℕ) : ℤ :=
  ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * t.choose j * (k - t).choose (r - j)

theorem moments :
    ∀ (k t : Fin 16), (k.val = 14 ∨ k.val = 15) → t.val ≤ k.val →
    let z : ℤ := k.val - 2 * (t.val : ℤ)
    binaryK k t 1 = z ∧ 2 * binaryK k t 2 = z ^ 2 - k.val ∧
    6 * binaryK k t 3 = z ^ 3 - (3 * k.val - 2) * z := by
  decide +kernel

/-- Multiplication modulo ω² + ω + 1 in the basis (1, ω). -/
def digitMul (x y : Digit) : Digit :=
  ((x.1 && y.1) ^^ (x.2 && y.2),
    (x.1 && y.2) ^^ (x.2 && y.1) ^^ (x.2 && y.2))

def evaluate (x : Message) (t : Digit) : Digit :=
  plus x.1 (plus (digitMul t x.2.1) (digitMul (digitMul t t) x.2.2))

theorem outer_description :
    (∀ x, digitMul (false,true) x = rot x) ∧
    (∀ x : Message, outer x 0 = evaluate x (false,false) ∧ outer x 1 = x.2.2 ∧
      outer x 2 = evaluate x (true,false) ∧ outer x 3 = evaluate x (false,true) ∧
      outer x 4 = evaluate x (true,true)) := by
  decide +kernel

theorem outer_attained :
    #{a | outer (zeroDigit,(true,false),zeroDigit) a ≠
      outer (zeroDigit,zeroDigit,zeroDigit) a} = 3 := by decide +kernel

theorem inner_distance :
    ∀ x y : Digit, x ≠ y → #(diff inner x y) = 2 := by decide +kernel

theorem outer_scalar :
    ∀ (u : Digit) (x : Message) (k : Fin 5),
      outer (digitMul u x.1,digitMul u x.2.1,digitMul u x.2.2) k = digitMul u (outer x k) := by
  decide +kernel

end TensorFlatteningTests
