module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Flattenings of coordinate tensors. A padded matrix allows uniform row and
column types for different cuts. -/

@[expose] public section

namespace TensorFlatteningTests
variable {I H : Type*} [Fintype I] {K : Type*} [Field K] {n : I → ℕ}

abbrev Index (n : I → ℕ) := (i : I) → Fin (n i)
abbrev Tensor (K : Type*) (n : I → ℕ) := Index n → K

/-- A partial index on the side labelled b. -/
abbrev Side (n : I → ℕ) (c : I → Bool) (b : Bool) :=
  (i : {i // c i = b}) → Fin (n i)

def joinIndex (c : I → Bool) (x : Side n c true) (y : Side n c false) : Index n :=
  fun i => if h : c i = true then x ⟨i, h⟩ else y ⟨i, by simpa using h⟩

def flat (T : Tensor K n) (c : I → Bool) : Matrix (Side n c true) (Side n c false) K :=
  Matrix.of (fun x y => T (joinIndex c x y))

def stitch (c : I → Bool) (x y : Index n) : Index n :=
  fun i => if c i then x i else y i

def padded (T : Tensor K n) (c : I → Bool) : Matrix (Index n) (Index n) K :=
  Matrix.of (fun x y => T (stitch c x y))

variable [DecidableEq I]

/-- Repeating row and column indices does not alter the rank. -/
theorem rank_padded (T : Tensor K n) (c : I → Bool) (z : Index n) :
    (padded T c).rank = (flat T c).rank := by
  let take (b : Bool) (x : Index n) : Side n c b := fun i => x i
  let fill (b : Bool) (x : Side n c b) : Index n :=
    fun i => if h : c i = b then x ⟨i, h⟩ else z i
  have e1 : padded T c = (flat T c).submatrix (take true) (take false) := by
    ext x y
    change T _ = T _
    congr 1
  have e2 : flat T c = (padded T c).submatrix (fill true) (fill false) := by
    ext x y
    change T _ = T _
    congr 1
    funext i
    by_cases h : c i = true <;> simp [stitch, joinIndex, fill, h]
  exact le_antisymm (e1 ▸ (flat T c).rank_submatrix_le _ _)
    (e2 ▸ (padded T c).rank_submatrix_le _ _)

theorem rank_flat_neg (T : Tensor K n) (c : I → Bool) :
    (flat (-T) c).rank = (flat T c).rank := by
  have he : flat (-T) c = (-1 : K) • flat T c := by
    ext x y
    simp [flat]
  rw [he]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr (by simp))

def Pass (X : I → H → Bool) (T : Tensor K n) : Prop :=
  ∀ a, (flat T (fun i => X i a)).rank ≤ 2

def Detects (K : Type*) [Field K] (n : I → ℕ) (X : I → H → Bool) : Prop :=
  ∀ S : Set (Tensor K n), (∀ A ∈ S, ∀ B ∈ S, Pass X (A - B)) →
    ∀ A ∈ S, ∀ B ∈ S, ∀ c, (flat (A - B) c).rank ≤ 2

theorem detects_iff {X : I → H → Bool} :
    Detects K n X ↔ ∀ T : Tensor K n, Pass X T → ∀ c, (flat T c).rank ≤ 2 := by
  constructor
  · intro h T hT c
    have h0 : Pass X (0 : Tensor K n) := by
      intro a
      change (0 : Matrix _ _ K).rank ≤ 2
      rw [Matrix.rank_zero]
      decide
    have ht : Pass X (-T) := fun a => (rank_flat_neg T _).le.trans (hT a)
    have hs : ∀ A ∈ ({T, 0} : Set (Tensor K n)), ∀ B ∈ ({T, 0} : Set (Tensor K n)),
        Pass X (A - B) := by
      simp [hT, ht, h0]
    simpa using h {T, 0} hs T (by simp) 0 (by simp) c
  exact fun h _ hs A ha B hb => h _ (hs A ha B hb)

/-- A single outer product for a specified cut. -/
def Separated (c : I → Bool) (T : Tensor K n) : Prop :=
  ∃ u v : Tensor K n, ∀ x y, T (stitch c x y) = u x * v y

omit [Fintype I] [DecidableEq I] in
theorem Separated.mul {c : I → Bool} {A B : Tensor K n}
    (ha : Separated c A) (hb : Separated c B) : Separated c (A * B) := by
  obtain ⟨u,v,h⟩ := ha
  obtain ⟨w,z,g⟩ := hb
  refine ⟨u * w, v * z, ?_⟩
  intro x y
  simp only [Pi.mul_apply, h, g]
  exact mul_mul_mul_comm _ _ _ _

omit [Fintype I] [DecidableEq I] in
theorem separated_pair (c : I → Bool) {i j : I} (h : c i = c j)
    (f : ℕ → ℕ → K) : Separated c (n := n) (fun x => f (x i) (x j)) := by
  cases he : c j
  · exact ⟨1, fun y => f (y i) (y j), by simp [stitch, h, he]⟩
  exact ⟨fun x => f (x i) (x j), 1, by simp [stitch, h, he]⟩

/-- The same four functions must work for every pair of full assignments. -/
theorem rank_of_two_products {c : I → Bool} {T : Tensor K n} (z : Index n)
    (u v w t : Tensor K n)
    (eq : ∀ x y, T (stitch c x y) = u x * v y + w x * t y) :
    (flat T c).rank ≤ 2 := by
  let P : Matrix (Index n) Bool K := Matrix.of (fun x b => if b then u x else w x)
  let Q : Matrix Bool (Index n) K := Matrix.of (fun b y => if b then v y else t y)
  have he : padded T c = P * Q := by
    ext x y
    simp [padded, Matrix.mul_apply, P, Q, eq]
  rw [← rank_padded _ _ z, he]
  exact (Matrix.rank_mul_le_left P Q).trans (by simpa using P.rank_le_card_width)

theorem two_terms {c : I → Bool} {A B : Tensor K n} (z : Index n)
    (ha : Separated c A) (hb : Separated c B) :
    (flat (A + B) c).rank ≤ 2 := by
  obtain ⟨u,v,h⟩ := ha
  obtain ⟨w,t,g⟩ := hb
  exact rank_of_two_products z u v w t (fun x y => by simp [h, g])

end TensorFlatteningTests
