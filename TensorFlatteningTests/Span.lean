module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.LinearCombination

/-! Pivot formulas over an arbitrary field. -/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency

variable {m n K : Type*} [Field K] [Fintype n]

/-- A three-by-three determinant vanishes at rank at most two,
including for repeated row or column choices. -/
theorem minor_three (A : Matrix m n K) (h : A.rank ≤ 2)
    (f : Fin 3 → m) (g : Fin 3 → n) : (A.submatrix f g).det = 0 := by
  by_contra ne
  have hh := A.rank_submatrix_le f g
  rw [Matrix.rank_of_det_ne_zero ne,Fintype.card_fin] at hh
  omega

/-- Interpolate every row of a matrix of rank at most two from a nonzero
two-by-two minor. No assumption on the row index type is needed. -/
theorem interpolate (A : Matrix m n K) (h : A.rank ≤ 2)
    (x y z : m) (r s : n) (hd : A x r * A y s - A x s * A y r ≠ 0) (t : n) :
    A z t =
      (A z r * A y s - A z s * A y r) / (A x r * A y s - A x s * A y r) * A x t +
      (A x r * A z s - A x s * A z r) / (A x r * A y s - A x s * A y r) * A y t := by
  let f : Fin 3 → m := fun i => if i = 0 then x else if i = 1 then y else z
  let g : Fin 3 → n := fun i => if i = 0 then r else if i = 1 then s else t
  have hg := minor_three A h f g
  simp [Matrix.det_fin_three,f,g] at hg
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
  linear_combination hg

/-- Every row lies in the span of two specified nonproportional rows. -/
theorem rank_two_span (A : Matrix m n K) (h : A.rank ≤ 2)
    (x y : m) (r : n) (hr : A x r ≠ 0)
    (hy : ¬ ∃ a : K, ∀ t, A y t = a * A x t) (z : m) :
    ∃ a b : K, ∀ t, A z t = a * A x t + b * A y t := by
  have hh : ∃ s, A x r * A y s - A x s * A y r ≠ 0 := by
    by_contra! hn
    apply hy
    refine ⟨A y r / A x r, ?_⟩
    intro t
    rw [div_mul_eq_mul_div,eq_div_iff hr]
    linear_combination hn t
  obtain ⟨s,hd⟩ := hh
  exact ⟨_,_,interpolate A h x y z r s hd⟩

end TensorFlatteningTests.Sufficiency
