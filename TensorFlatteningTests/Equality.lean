module

public import TensorFlatteningTests.Kernel

/-! The distance distribution at equality for length 14. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

variable {I H : Type*} [Fintype I] [Fintype H]

omit [Fintype H] in
theorem Positive.row {K : I → I → ℤ} (h : Positive K)
    (hs : ∀ i j, K i j = K j i) (hz : ∑ i, ∑ j, K i j = 0) (r : I) :
    ∑ j, K r j = 0 := by
  classical
  have haux (t : ℤ) : 0 ≤ 2 * t * (∑ j, K r j) + K r r := by
    let e (i : I) : ℤ := if i = r then 1 else 0
    have he (i j : I) :
        (t + e i) * (t + e j) * K i j =
        t ^ 2 * K i j + t * (e i * K i j) + t * (e j * K i j) + e i * (e j * K i j) := by
      ring
    have hp := h (fun i => t + e i)
    simp only [he, sum_add_distrib, ← mul_sum, hz, mul_zero, zero_add] at hp
    have hr : ∑ i, K i r = ∑ i, K r i := sum_congr rfl (fun i _ => hs i r)
    simp [e, ite_mul, hr] at hp
    linarith
  have hp := haux (|K r r| + 1)
  have hn := haux (-(|K r r| + 1))
  have hh := le_abs_self (K r r)
  have hh' := abs_nonneg (K r r)
  by_contra he
  rcases lt_or_gt_of_ne he with hlt|hgt
  · have : ∑ j, K r j ≤ -1 := by omega
    nlinarith
  have : 1 ≤ ∑ j, K r j := by omega
  nlinarith

/-- The product on the three columns, with every repeated index excluded. -/
theorem psd_distinct (X : I → H → Bool) :
    Positive (fun i j => dot X i j ^ 3 - (3 * (Fintype.card H : ℤ) - 2) * dot X i j) := by
  classical
  let s (a : H) (i j : I) := sign (X i a) * sign (X j a)
  let A (a b c : H) (i j : I) :=
    if a = b ∨ a = c ∨ b = c then (0 : ℤ) else s a i j * (s b i j * s c i j)
  have ha (a b c : H) : Positive (A a b c) := by
    by_cases h : a = b ∨ a = c ∨ b = c
    · intro w
      simp [A, h]
    simp only [A, ite_eq_right h]
    exact ((Positive.outer (fun i => sign (X i c))).scale
      (fun i => sign (X i b))).scale (fun i => sign (X i a))
  have he (i j : I) : dot X i j ^ 3 - (3 * (Fintype.card H : ℤ) - 2) * dot X i j =
      ∑ a, ∑ b, ∑ c, A a b c i j := by
    have hsq (a : H) : s a i j * s a i j = 1 := by
      unfold s
      cases X i a <;> cases X j a <;> decide
    have id (a b c : H) : A a b c i j =
        s a i j * (s b i j * s c i j) -
        (if a = b then s c i j else 0) -
        (if a = c then s b i j else 0) -
        (if b = c then s a i j else 0) +
        (if a = b then (if a = c then 2 * s a i j else 0) else 0) := by
      unfold A
      by_cases ab : a = b
      · subst b
        by_cases ac : a = c
        · subst c
          simp [hsq]
          ring
        simp [ac, ← mul_assoc, hsq]
      by_cases ac : a = c
      · subst c
        simp [ab, Ne.symm ab, mul_left_comm (s a i j), hsq]
      by_cases bc : b = c
      · subst c
        simp [ab, hsq]
      simp [ab, ac, bc]
    change (∑ a, s a i j) ^ 3 - (3 * (Fintype.card H : ℤ) - 2) * (∑ a, s a i j) = _
    simp only [id, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_irrel,
      sum_const, card_univ, nsmul_eq_mul, sum_ite_eq, mul_zero, ← sum_mul, mem_univ, ite_true]
    ring
  simp_rw [he]
  exact Positive.sum _ (fun a => Positive.sum _ (fun b =>
    Positive.sum (A a b) (ha a b)))

theorem Positive.parity_mul {K : I → I → ℤ} (h : Positive K) (X : I → H → Bool) :
    Positive (fun i j => (-1 : ℤ) ^ #(diff X i j) * K i j) := by
  have he (i j : I) : (-1 : ℤ) ^ #(diff X i j) =
      (∏ a, sign (X i a)) * ∏ a, sign (X j a) := by
    rw [← prod_mul_distrib, ← prod_const]
    unfold diff
    rw [prod_filter]
    apply prod_congr rfl
    intro a _
    cases X i a <;> cases X j a <;> decide
  simp_rw [he]
  exact h.scale _

/-- The odd-distance terms are tilted to make all unwanted values strict. -/
def test14 (a : ℕ) : ℤ :=
  let z : ℤ := 14 - 2 * a
  81 * z + 192 * (z ^ 2 - 14) + 25 * z ^ 3 +
    7 * ((-1) ^ a * (z ^ 3 - 40 * z)) + 71 * (z * (-1) ^ a)

theorem test14_zero : test14 0 = 120960 := by decide

theorem equality14 (X : I → H → Bool) (hd : Fintype.card I = 64) (hn : Fintype.card H = 14)
    (hm : ∀ i j, i ≠ j → 6 ≤ #(diff X i j)) :
    (∀ i j, i ≠ j → #(diff X i j) = 6 ∨ #(diff X i j) = 8 ∨ #(diff X i j) = 10) ∧
    (∀ i, ∑ j, dot X i j = 0) ∧
    (∀ i, ∑ j, (dot X i j ^ 2 - (Fintype.card H : ℤ)) = 0) := by
  classical
  let D (i j : I) := ((if i = j then (122880 : ℤ) else 0) - 1920) - test14 #(diff X i j)
  have check : ∀ a : Fin 15, 6 ≤ a.val →
      test14 a.val ≤ -1920 ∧ (test14 a.val = -1920 → a.val = 6 ∨ a.val = 8 ∨ a.val = 10) :=
    by decide
  have small (i j : I) (ne : i ≠ j) := check
    ⟨#(diff X i j), by have hh := card_le_univ (diff X i j); omega⟩ (hm i j ne)
  have hnD (i j : I) : 0 ≤ D i j := by
    by_cases ne : i = j
    · subst j
      unfold D
      rw [diff_self, card_empty, ite_eq_left rfl, test14_zero]
      decide
    unfold D
    rw [ite_eq_right ne, zero_sub, sub_nonneg]
    exact (small i j ne).1
  have hg : 0 ≤ ∑ i, ∑ j, D i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hnD i j
  have he (i j : I) : test14 #(diff X i j) =
      81 * dot X i j + 192 * (dot X i j ^ 2 - (Fintype.card H : ℤ)) + 25 * dot X i j ^ 3 +
      7 * ((-1) ^ #(diff X i j) * (dot X i j ^ 3 -
      (3 * (Fintype.card H : ℤ) - 2) * dot X i j)) + 71 * (dot X i j * (-1) ^ #(diff X i j)) := by
    simp [dot_eq, hn, test14]
  have hs : ∑ i, ∑ j, D i j = -(∑ i, ∑ j, test14 #(diff X i j)) := by
    simp only [D, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      hd, nsmul_eq_mul]
    ring
  simp_rw [he] at hs
  simp only [sum_add_distrib, ← mul_sum] at hs
  have h1 := (psd_dot X).total
  have h2 := (psd_square X).total
  have h3 := (psd_cube X).total
  have h4 := ((psd_distinct X).parity_mul X).total
  have h5 := ((psd_parity X).dot_mul X).total
  have hz : ∑ i, ∑ j, D i j = 0 := by omega
  have hdot (i j) : dot X i j = dot X j i := by
    rw [dot_eq, dot_eq, diff_comm]
  refine ⟨?_, (psd_dot X).row hdot (by omega),
    (psd_square X).row (fun i j => by rw [hdot i j]) (by omega)⟩
  intro i j ne
  have a := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ =>
    hnD i j))).mp hz i (mem_univ _)
  have b := (sum_eq_zero_iff_of_nonneg (fun j _ => hnD i j)).mp a j (mem_univ _)
  unfold D at b
  rw [ite_eq_right ne, zero_sub, sub_eq_zero] at b
  exact (small i j ne).2 b.symm

/-- The radial counts are the same at every centre. -/
theorem distribution (X : I → H → Bool) (hd : Fintype.card I = 64) (hn : Fintype.card H = 14)
    (hm : ∀ i j, i ≠ j → 6 ≤ #(diff X i j)) (i : I) :
    #{j | #(diff X i j) = 6} = 42 ∧ #{j | #(diff X i j) = 8} = 7 ∧
    #{j | #(diff X i j) = 10} = 14 := by
  classical
  obtain ⟨h, h1, h2⟩ := equality14 X hd hn hm
  let A (a : ℕ) (j : I) : ℤ := if #(diff X i j) = a then 1 else 0
  let e (j : I) : ℤ := if i = j then 1 else 0
  have he (j : I) :
    (e j + A 6 j + A 8 j + A 10 j = 1) ∧
    (14 * e j + 2 * A 6 j - 2 * A 8 j - 6 * A 10 j = dot X i j) ∧
    (182 * e j - 10 * A 6 j - 10 * A 8 j + 22 * A 10 j =
      dot X i j ^ 2 - (Fintype.card H : ℤ)) := by
    by_cases eq : i = j
    · subst j
      simp [dot_eq, hn, e, A]
    rcases h i j eq with h6|h8|h10 <;> simp [dot_eq, e, A, *]
  have h0' := sum_congr (s₂ := univ) rfl (fun j _ => (he j).1)
  have h1' := sum_congr (s₂ := univ) rfl (fun j _ => (he j).2.1)
  have h2' := sum_congr (s₂ := univ) rfl (fun j _ => (he j).2.2)
  rw [h1] at h1'
  rw [h2] at h2'
  have hE : ∑ j, e j = 1 := by simp [e]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, A, hE, sum_boole,
    sum_const, card_univ, hd, nsmul_eq_mul] at h0' h1' h2'
  omega

end TensorFlatteningTests
