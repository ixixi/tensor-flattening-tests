module

public import TensorFlatteningTests.Packing

/-! A short integer certificate for the number of pairs at distance six. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

variable {I H : Type*} [Fintype I]

/-- Nonnegativity of the quadratic form at every integral vector. -/
def Positive (K : I → I → ℤ) : Prop :=
  ∀ w : I → ℤ, 0 ≤ ∑ i, ∑ j, w i * w j * K i j

theorem Positive.outer (v : I → ℤ) : Positive (fun i j => v i * v j) := by
  intro w
  have h := sq_nonneg (∑ i, w i * v i)
  rw [pow_two, sum_mul_sum] at h
  convert h using 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem Positive.sum {J : Type*} [Fintype J] (K : J → I → I → ℤ)
    (h : ∀ a, Positive (K a)) : Positive (fun i j => ∑ a, K a i j) := by
  intro w
  simp only [mul_sum]
  simp_rw [sum_comm (s := univ) (t := univ) (f := fun (j : I) (a : J) =>
    w _ * w j * K a _ j)]
  rw [sum_comm]
  exact sum_nonneg (fun a _ => h a w)

theorem Positive.scale {K : I → I → ℤ} (h : Positive K) (v : I → ℤ) :
    Positive (fun i j => v i * v j * K i j) := by
  intro w
  convert h (fun i => w i * v i) using 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def sign (b : Bool) : ℤ := if b then -1 else 1

variable [Fintype H]

/-- The sign inner product. -/
def dot (X : I → H → Bool) (i j : I) : ℤ :=
  ∑ a, sign (X i a) * sign (X j a)

omit [Fintype I] in
theorem dot_eq (X : I → H → Bool) (i j : I) :
    dot X i j = Fintype.card H - 2 * (#(diff X i j) : ℤ) := by
  calc
    _ = ∑ a, ((1 : ℤ) - 2 * (if X i a ≠ X j a then 1 else 0)) := by
      apply sum_congr rfl
      intro a _
      cases X i a <;> cases X j a <;> decide
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp [diff]

theorem psd_dot (X : I → H → Bool) : Positive (dot X) :=
  Positive.sum (fun a i j => sign (X i a) * sign (X j a))
    (fun a => Positive.outer (fun i => sign (X i a)))

theorem Positive.dot_mul {K : I → I → ℤ} (h : Positive K) (X : I → H → Bool) :
    Positive (fun i j => dot X i j * K i j) := by
  simp only [dot, sum_mul]
  exact Positive.sum (fun a i j => sign (X i a) * sign (X j a) * K i j)
    (fun a => h.scale (fun i => sign (X i a)))

theorem psd_cube (X : I → H → Bool) : Positive (fun i j => dot X i j ^ 3) := by
  have h := ((psd_dot X).dot_mul X).dot_mul X
  simpa only [pow_succ', pow_zero, mul_one] using h

theorem psd_parity (X : I → H → Bool) :
    Positive (fun i j => (-1 : ℤ) ^ #(diff X i j)) := by
  have he (i j : I) : (-1 : ℤ) ^ #(diff X i j) =
      (∏ a, sign (X i a)) * ∏ a, sign (X j a) := by
    rw [← prod_mul_distrib, ← prod_const]
    unfold diff
    rw [prod_filter]
    apply prod_congr rfl
    intro a _
    cases X i a <;> cases X j a <;> decide
  simp_rw [he]
  exact Positive.outer _

theorem psd_square (X : I → H → Bool) :
    Positive (fun i j => dot X i j ^ 2 - (Fintype.card H : ℤ)) := by
  classical
  let A (a b : H) (i j : I) :=
    if a = b then (0 : ℤ) else
      sign (X i a) * sign (X j a) * (sign (X i b) * sign (X j b))
  have h (a b : H) : Positive (A a b) := by
    by_cases ab : a = b
    · intro w
      simp [A, ab]
    simp only [A, ite_eq_right ab]
    exact (Positive.outer (fun i => sign (X i b))).scale (fun i => sign (X i a))
  have he (i j : I) : dot X i j ^ 2 - (Fintype.card H : ℤ) =
      ∑ a, ∑ b, A a b i j := by
    have es : (Fintype.card H : ℤ) = ∑ a : H, ∑ b : H, if a = b then (1 : ℤ) else 0 := by
      simp
    rw [es, pow_two, dot, sum_mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    unfold A
    by_cases ab : a = b
    · subst b
      simp only [ite_true]
      cases X i a <;> cases X j a <;> decide
    simp [ab]
  simp_rw [he]
  exact Positive.sum (fun a i j => ∑ b, A a b i j) (fun a => Positive.sum (A a) (h a))

theorem Positive.total {K : I → I → ℤ} (h : Positive K) : 0 ≤ ∑ i, ∑ j, K i j := by
  simpa using h (fun _ => 1)

/-- Six times the certificate in the Krawtchouk basis, expressed in moments. -/
def certificate (a : ℕ) : ℤ :=
  let z : ℤ := 15 - 2 * a
  z ^ 3 + 15 * (z ^ 2 - 15) + 53 * z + 6 * (z * (-1) ^ a) + 54 * (-1) ^ a

theorem certificate_zero : certificate 0 = 7464 := by decide

theorem certificate_nonneg (X : I → H → Bool) (hn : Fintype.card H = 15) :
    0 ≤ ∑ i, ∑ j, certificate #(diff X i j) := by
  have he (i j : I) : certificate #(diff X i j) =
      dot X i j ^ 3 + 15 * (dot X i j ^ 2 - (Fintype.card H : ℤ)) +
      53 * dot X i j + 6 * (dot X i j * (-1) ^ #(diff X i j)) +
      54 * (-1) ^ #(diff X i j) := by
    simp [certificate, dot_eq, hn]
  simp_rw [he]
  simp only [sum_add_distrib, ← mul_sum]
  have h1 := (psd_dot X).total
  have h2 := (psd_square X).total
  have h3 := (psd_cube X).total
  have h4 := ((psd_parity X).dot_mul X).total
  have h5 := (psd_parity X).total
  omega

theorem certificate_le (a : ℕ) (hl : 6 ≤ a) (hu : a ≤ 15) :
    certificate a ≤ -216 + 384 * (if a = 6 then 1 else 0) := by
  have check : ∀ t : Fin 16, 6 ≤ t.val →
      certificate t.val ≤ -216 + 384 * (if t.val = 6 then 1 else 0) := by decide
  exact check ⟨a, by omega⟩ hl

theorem edge_lower (X : I → H → Bool) (hd : Fintype.card I = 65) (hn : Fintype.card H = 15)
    (hm : ∀ i j : I, i ≠ j → 6 ≤ #(diff X i j)) :
    65 * 6360 ≤ 384 * edges X := by
  classical
  have he (i j : I) : certificate #(diff X i j) ≤
      (-216 + (if i = j then 7680 else 0)) +
      384 * (if #(diff X i j) = 6 then 1 else 0) := by
    by_cases hij : i = j
    · subst j
      rw [diff_self, card_empty, ite_eq_left rfl, certificate_zero]
      decide
    rw [ite_eq_right hij, add_zero]
    exact certificate_le _ (hm i j hij) ((card_le_univ _).trans hn.le)
  have hc := (certificate_nonneg X hn).trans
    (sum_le_sum (fun i _ => sum_le_sum (fun j _ => he i j)))
  simp only [sum_add_distrib, ← mul_sum] at hc
  change 0 ≤ _ + 384 * edges X at hc
  simp [hd] at hc
  omega

/-- Weak separation of disjoint pairs already rules out a 65th row. -/
theorem Four.max_rows {X : I → H → Bool} (h : Four X) (hn : Fintype.card H ≤ 15) :
    Fintype.card I ≤ 64 := by
  classical
  by_contra! hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 65) ≤ Fintype.card I by simp; omega)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card H ≤ Fintype.card (Fin 15) by simpa)
  let Y : Fin 65 → Fin 15 → Bool := fun i => Function.extend f (X (e i)) (fun _ => false)
  have he (i : Fin 65) (a : H) : Y i (f a) = X (e i) a :=
    f.injective.extend_apply _ _ _
  have hy : Four Y := by
    intro i j r s ij rs ri rj si sj
    obtain ⟨a, ha, hb⟩ := h.restrict e ij rs ri rj si sj
    refine ⟨f a, ?_, ?_⟩
    · rw [he, he]; exact ha
    rw [he, he]; exact hb
  have hu := hy.edge_bound (by simp) (by simp)
  have hl := edge_lower Y (by simp) (by simp) (fun _ _ ne => hy.min_dist (by simp) ne)
  omega

end TensorFlatteningTests
