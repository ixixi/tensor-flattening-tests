module

public import Mathlib.Tactic.FinCases
public import TensorFlatteningTests.Flattening
public import TensorFlatteningTests.Kernel

/-! A tensor supported on two equal pairs of bits detects a missed test. -/

@[expose] public section

namespace TensorFlatteningTests
variable {I H : Type*} {K : Type*} [Field K] {n : I → ℕ}

def indicator (K : Type*) [Field K] (i : I) (a : ℕ) : Tensor K n :=
  fun x => if (x i).val = a then 1 else 0

def bell (K : Type*) [Field K] (i j : I) : Tensor K n :=
  indicator K i 0 * indicator K j 0 + indicator K i 1 * indicator K j 1

theorem indicator_sep (c : I → Bool) (i : I) (a : ℕ) :
    Separated c (n := n) (indicator K i a) :=
  separated_pair c (i := i) rfl (fun x _ => if x = a then 1 else 0)

theorem bell_sep {c : I → Bool} {i j : I} (h : c i = c j) :
    Separated c (n := n) (bell K i j) :=
  separated_pair (K := K) c h (fun x y =>
    (if x = 0 then 1 else 0) * (if y = 0 then 1 else 0) +
    (if x = 1 then 1 else 0) * (if y = 1 then 1 else 0))

def base (hd : ∀ i, 2 ≤ n i) : Index n := fun i => ⟨0, by have := hd i; omega⟩

variable [Fintype I] [DecidableEq I]

theorem bell_small (hd : ∀ i, 2 ≤ n i) {c : I → Bool} {i j : I}
    (h : c i = c j) (r s : I) : (flat (n := n) (bell K i j * bell K r s) c).rank ≤ 2 := by
  unfold bell
  rw [mul_add]
  exact two_terms (base hd)
    ((bell_sep h).mul ((indicator_sep _ _ _).mul (indicator_sep _ _ _)))
    ((bell_sep h).mul ((indicator_sep _ _ _).mul (indicator_sep _ _ _)))

/-- An identity block gives a lower bound without a determinant computation. -/
theorem rank_of_identity {L : Type*} [Fintype L] (z : Index n)
    (T : Tensor K n) (c : I → Bool) (R C : L → Index n) [DecidableEq L]
    (he : ∀ u v, T (stitch c (R u) (C v)) = if u = v then 1 else 0) :
    Fintype.card L ≤ (flat T c).rank := by
  have e : (padded T c).submatrix R C = 1 := by
    ext u v
    rw [Matrix.one_apply]
    exact he u v
  have h := Matrix.rank_submatrix_le (padded T c) R C
  rw [e, Matrix.rank_one, rank_padded T c z] at h
  exact h

private theorem bit_pair (a b : Fin 2) :
    ((if a.val = 0 then (1 : K) else 0) * (if b.val = 0 then 1 else 0) +
    (if a.val = 1 then 1 else 0) * (if b.val = 1 then 1 else 0)) =
    if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp

theorem bell_large (hd : ∀ i, 2 ≤ n i) {i j r s : I}
    (ri : r ≠ i) (rj : r ≠ j) (si : s ≠ i) (sj : s ≠ j) (c : I → Bool)
    (ij : c i ≠ c j) (rs : c r ≠ c s) :
    4 ≤ (flat (n := n) (bell K i j * bell K r s) c).rank := by
  let R (u : Fin 2 × Fin 2) (a : I) :=
    Fin.castLE (hd a) (if a = i ∨ a = j then u.1 else u.2)
  have he (u v : Fin 2 × Fin 2) :
      ((bell K i j * bell K r s) : Tensor K n) (stitch c (R u) (R v)) =
        if u = v then 1 else 0 := by
    have ej : c j = !(c i) := by cases e1 : c i <;> cases e2 : c j <;> simp_all
    have es : c s = !(c r) := by cases e1 : c r <;> cases e2 : c s <;> simp_all
    simp only [bell, Pi.mul_apply, Pi.add_apply, indicator, stitch, R, ri, rj, si, sj,
      ej, es, true_or, or_true, or_self, ite_true, ite_false, apply_ite Fin.val,
      Fin.val_castLE]
    cases h1 : c i <;> cases h2 : c r <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, bit_pair] <;>
      simp [Prod.ext_iff, mul_ite] <;> split_ifs <;> grind
  have h4 := rank_of_identity (base hd) (bell K i j * bell K r s) c R R he
  simp at h4
  omega

theorem bell_hit (hd : ∀ i, 2 ≤ n i) {i j r s : I}
    (ri : r ≠ i) (rj : r ≠ j) (si : s ≠ i) (sj : s ≠ j) (c : I → Bool) :
    2 < (flat (n := n) (bell K i j * bell K r s) c).rank ↔ c i ≠ c j ∧ c r ≠ c s := by
  constructor
  · intro h
    refine ⟨fun e => (not_lt_of_ge (bell_small hd e r s)) h, fun e => ?_⟩
    rw [mul_comm] at h
    exact (not_lt_of_ge (bell_small hd e i j)) h
  rintro ⟨ij, rs⟩
  have := bell_large (K := K) hd ri rj si sj c ij rs
  omega

variable {X : I → H → Bool}

theorem Detects.four (h : Detects K n X) (hd : ∀ i, 2 ≤ n i) : Four X := by
  intro i j r s ij rs ri rj si sj
  by_contra! hn
  have ht : Pass X (n := n) (bell K i j * bell K r s) := by
    intro a
    exact le_of_not_gt (fun hl =>
      let e := (bell_hit hd ri rj si sj (fun l => X l a)).mp hl
      e.2 (hn a e.1))
  let c (a : I) := decide (a = i ∨ a = r)
  have hc := bell_large (K := K) hd ri rj si sj c
    (by simp [c, ij.symm, rj.symm]) (by simp [c, si, rs.symm])
  have hu := detects_iff.mp h _ ht c
  omega

theorem Detects.max_axes [Fintype H] (h : Detects K n X) (hd : ∀ i, 2 ≤ n i)
    (hn : Fintype.card H ≤ 15) : Fintype.card I ≤ 64 := (h.four hd).max_rows hn

end TensorFlatteningTests
