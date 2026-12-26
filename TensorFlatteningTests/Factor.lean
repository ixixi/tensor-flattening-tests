module

public import TensorFlatteningTests.Cuts
public import TensorFlatteningTests.Separation
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
Rank-one flattenings and the rank product formula.
Every auxiliary square matrix is indexed by all assignments. In particular,
the formula can be proved without reindexing dependent partial assignments.
-/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency
open Matrix
open scoped Kronecker

variable {m l I K : Type*} [Field K]

section Kron
variable [Fintype m] [Fintype l]

private theorem to_diag [DecidableEq m] (A : Matrix m m K) :
    ∃ (L R : Matrix m m K) (u : m → K), IsUnit L.det ∧ IsUnit R.det ∧
      L * A * R = diagonal u := by
  obtain ⟨L,R,e,hL,hR,h⟩ := A.exists_rank_normal_form
  rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv] at h
  exact ⟨L,R,_,(isUnit_iff_isUnit_det _).mp hL,(isUnit_iff_isUnit_det _).mp hR,h⟩

private theorem diag_rank [DecidableEq m] [DecidableEq l] (u : m → K) (v : l → K) :
    ((diagonal u) ⊗ₖ (diagonal v)).rank = (diagonal u).rank * (diagonal v).rank := by
  classical
  rw [diagonal_kronecker_diagonal, rank_diagonal, rank_diagonal, rank_diagonal,
    ← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun x => (⟨x.1.1, left_ne_zero_of_mul x.2⟩, ⟨x.1.2, right_ne_zero_of_mul x.2⟩)
      invFun := fun x => ⟨(x.1.1,x.2.1),mul_ne_zero x.1.2 x.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }

/-- Rank of a Kronecker product of finite square matrices over a field. -/
theorem rank_kron (A : Matrix m m K) (B : Matrix l l K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨L,R,u,hL,hR,h⟩ := to_diag A
  obtain ⟨P,Q,v,hP,hQ,g⟩ := to_diag B
  have ht := diag_rank u v
  have hLP : IsUnit (L ⊗ₖ P).det := by
    rw [det_kronecker]
    exact (hL.pow _).mul (hP.pow _)
  have hRQ : IsUnit (R ⊗ₖ Q).det := by
    rw [det_kronecker]
    exact (hR.pow _).mul (hQ.pow _)
  rw [← h, ← g, mul_kronecker_mul, mul_kronecker_mul,
    rank_mul_eq_left_of_isUnit_det _ _ hRQ, rank_mul_eq_right_of_isUnit_det _ _ hLP,
    rank_mul_eq_left_of_isUnit_det _ _ hR, rank_mul_eq_right_of_isUnit_det _ _ hL,
    rank_mul_eq_left_of_isUnit_det _ _ hQ, rank_mul_eq_right_of_isUnit_det _ _ hP] at ht
  exact ht

end Kron

variable [Fintype I] [DecidableEq I] {n : I → ℕ} {T : Tensor K n} {c d : I → Bool}

omit [Fintype I] [DecidableEq I] in
@[simp] theorem stitch_self (c : I → Bool) (x : Index n) : stitch c x x = x := by
  funext i
  simp [stitch]

theorem rank_pos (h : T ≠ 0) (c : I → Bool) : 1 ≤ (flat T c).rank := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  change T x ≠ 0 at hx
  let f : Fin 1 → Index n := fun _ => x
  have hg : ((padded T c).submatrix f f).det ≠ 0 := by
    simpa [det_fin_one, padded, f] using hx
  have H := rank_submatrix_le (padded T c) f f
  rw [rank_of_det_ne_zero hg, Fintype.card_fin, rank_padded _ _ x] at H
  exact H

/-- Invariance of a product under exchanging one side of the two indices. -/
theorem rank_one_swap (h : (flat T c).rank ≤ 1) (x y : Index n) :
    T x * T y = T (stitch c x y) * T (stitch c y x) := by
  let f : Fin 2 → Index n := fun i => if i = 0 then x else y
  have hg : ((padded T c).submatrix f f).det = 0 := by
    by_contra hd
    have H := rank_submatrix_le (padded T c) f f
    rw [rank_of_det_ne_zero hd, Fintype.card_fin, rank_padded _ _ x] at H
    omega
  simpa [det_fin_two, padded, f, sub_eq_zero] using hg

theorem separated_of_rank_le_one (h : (flat T c).rank ≤ 1) : Separated c T := by
  by_cases h0 : T = 0
  · exact ⟨0,0,by simp [h0]⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h0
  change T z ≠ 0 at hz
  refine ⟨fun x => T (stitch c x z),fun y => T (stitch c z y) / T z, ?_⟩
  intro x y
  have e := rank_one_swap h (stitch c x y) z
  have e1 : stitch c (stitch c x y) z = stitch c x z := by
    funext i
    cases hi : c i <;> simp [stitch, hi]
  have e2 : stitch c z (stitch c x y) = stitch c z y := by
    funext i
    cases hi : c i <;> simp [stitch, hi]
  rw [e1,e2] at e
  rw [← mul_div_assoc, eq_div_iff hz]
  exact e

theorem rank_le_one_iff (z : Index n) : (flat T c).rank ≤ 1 ↔ Separated c T := by
  refine ⟨separated_of_rank_le_one, ?_⟩
  rintro ⟨u,v,h⟩
  have e : padded T c = vecMulVec u v := Matrix.ext fun i j => h i j
  rw [← rank_padded _ _ z, e]
  exact rank_vecMulVec_le u v

omit [Fintype I] [DecidableEq I] in
private theorem stitch_twice (c : I → Bool) (x y : Index n × Index n)
    (e : y = (stitch c x.1 x.2, stitch c x.2 x.1)) :
    (stitch c y.1 y.2, stitch c y.2 y.1) = x := by
  subst y
  apply Prod.ext <;> funext i <;> cases hi : c i <;> simp [stitch, hi]

/-- The product formula at a rank-one cut. It also holds for a zero tensor. -/
theorem rank_split (h : (flat T c).rank ≤ 1) (d : I → Bool) :
    (flat T (fun i => c i && d i)).rank *
      (flat T (fun i => !c i && d i)).rank = (flat T d).rank := by
  by_cases h0 : T = 0
  · have e (b : I → Bool) : (flat T b).rank = 0 := by
      subst T
      exact rank_zero
    rw [e, e, e, mul_zero]
  obtain ⟨z,_⟩ := Function.ne_iff.mp h0
  let g : Index n × Index n → Index n × Index n := fun x =>
    (stitch c x.1 x.2, stitch c x.2 x.1)
  let e : Index n × Index n ≃ Index n × Index n :=
    ⟨g,g, fun x => stitch_twice c x (g x) rfl, fun x => stitch_twice c x (g x) rfl⟩
  let f : I → Bool := fun _ => false
  have hk : padded T (fun i => c i && d i) ⊗ₖ padded T (fun i => !c i && d i) =
      (padded T d ⊗ₖ padded T f).submatrix e e := by
    ext ⟨x,y⟩ ⟨w,t⟩
    change T (stitch _ x w) * T (stitch _ y t) =
      T (stitch d (stitch c x y) (stitch c w t)) *
        T (stitch f (stitch c y x) (stitch c t w))
    rw [rank_one_swap h]
    congr 2 <;> funext i <;> cases hi : c i <;> cases hj : d i <;> simp [stitch, f, hi, hj]
  have hr := congrArg Matrix.rank hk
  have ho : (flat T f).rank = 1 :=
    le_antisymm (rank_constant T false) (rank_pos h0 f)
  rw [rank_submatrix, rank_kron, rank_kron, rank_padded _ _ z, rank_padded _ _ z,
    rank_padded _ _ z, rank_padded _ _ z, ho, mul_one] at hr
  exact hr

end TensorFlatteningTests.Sufficiency
