module

public import TensorFlatteningTests.Pivot
public import TensorFlatteningTests.Span

/-! Recover a four-block tensor from two one-sided contractions.
The argument works over the original field, including characteristic two. -/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency

open Module Submodule

section Algebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A linear image of rank two certifies that the input vectors span a plane. -/
theorem span_of_rows {m n : Type*} [Fintype m] [Fintype n]
    (U : Submodule K V) (hu : finrank K U ≤ 2)
    (P : m → V) (hp : ∀ b, P b ∈ U) (A : Matrix m n K) (ha : 2 ≤ A.rank)
    (g : V →ₗ[K] n → K) (hg : ∀ b, g (P b) = A.row b) :
    span K (Set.range P) = U ∧ A.rank ≤ 2 := by
  have hle : span K (Set.range P) ≤ U :=
    span_le.mpr (Set.range_subset_iff.mpr hp)
  have hr : A.rank ≤ finrank K (span K (Set.range P)) := by
    rw [Matrix.rank_eq_finrank_span_row]
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le g _)
    refine span_le.mpr (Set.range_subset_iff.mpr fun b => ?_)
    exact Submodule.mem_map.mpr ⟨P b, subset_span (Set.mem_range_self b), hg b⟩
  exact ⟨Submodule.eq_of_le_of_finrank_le hle (hu.trans (ha.trans hr)),
    hr.trans ((Submodule.finrank_mono hle).trans hu)⟩

/-- A bilinear map with a nonzero two-sided unit on a plane is symmetric there.
No closure under the map is needed. -/
theorem symmetric_of_unit (U : Submodule K V) (hu : finrank K U ≤ 2)
    (g : V →ₗ[K] V →ₗ[K] V) (M : V) (hm : M ∈ U) (hne : M ≠ 0)
    (hl : ∀ X ∈ U, g M X = X) (hr : ∀ X ∈ U, g X M = X)
    {P Q : V} (hp : P ∈ U) (hq : Q ∈ U) : g P Q = g Q P := by
  by_cases h : ∃ a : K, a • M = P
  · obtain ⟨a, rfl⟩ := h
    simp only [map_smul, LinearMap.smul_apply, hl _ hq, hr _ hq]
  have hi : LinearIndependent K ![P, M] :=
    linearIndependent_fin2.mpr ⟨hne, fun a ha => h ⟨a, ha⟩⟩
  have he : span K (Set.range ![P, M]) = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · refine span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
      fin_cases i
      · exact hp
      · exact hm
    rwa [finrank_span_eq_card hi, Fintype.card_fin]
  rw [← he] at hq
  refine LinearMap.eqOn_span (f := g P) (g := g.flip P) ?_ hq
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · rfl
  · exact (hr _ hp).trans (hl _ hp).symm

end Algebra

variable {J K : Type*} [Fintype J] [Field K]

/-- A block viewed as a vector with coordinates (a,d). -/
abbrev Slice (J K : Type*) := J × J → K

def block (F : Blocks J K) (b c : J) : Slice J K :=
  (matBC F).row (b,c)

/-- The bilinear evaluation on the two input spaces. -/
def evalBC (F : Blocks J K) (s t : J → K) : Slice J K :=
  fun ad => contract F s t ad.1 ad.2

def leftFamily (F : Blocks J K) (t : J → K) (b : J) : Slice J K :=
  ∑ c, t c • block F b c

def rightFamily (F : Blocks J K) (s : J → K) (c : J) : Slice J K :=
  ∑ b, s b • block F b c

theorem sum_leftFamily (F : Blocks J K) (s t : J → K) :
    evalBC F s t = ∑ b, s b • leftFamily F t b := by
  funext ad
  simp only [evalBC, contract, Matrix.of_apply, leftFamily,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem sum_rightFamily (F : Blocks J K) (s t : J → K) :
    evalBC F s t = ∑ c, t c • rightFamily F s c := by
  rw [sum_leftFamily]
  simp only [leftFamily, rightFamily, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- The two families of one-sided contractions span the same plane. Consequently,
the evaluation is a two-sided unit there, and the reconstruction can be reversed. -/
theorem two_sided (F : Blocks J K) (s t : J → K)
    (hbc : (matBC F).rank ≤ 2) (hb : 2 ≤ (matB F).rank) (hc : 2 ≤ (matC F).rank)
    (hm : evalBC F s t ≠ 0)
    (g : Slice J K →ₗ[K] Slice J K →ₗ[K] Slice J K)
    (hg : ∀ b c, g (leftFamily F t b) (rightFamily F s c) = block F b c) :
    (matB F).rank ≤ 2 ∧ (matC F).rank ≤ 2 ∧
    (∀ b c, g (evalBC F s t) (block F b c) = block F b c) ∧
    (∀ b c, g (block F b c) (evalBC F s t) = block F b c) ∧
    (∀ b c, g (rightFamily F s c) (leftFamily F t b) = block F b c) := by
  let U := span K (Set.range (matBC F).row)
  let P := leftFamily F t
  let Q := rightFamily F s
  let M := evalBC F s t
  have hu : finrank K U ≤ 2 := (matBC F).rank_eq_finrank_span_row ▸ hbc
  have hx (b c : J) : block F b c ∈ U := subset_span (Set.mem_range_self (b,c))
  have hp (b : J) : P b ∈ U := U.sum_mem fun c _ => U.smul_mem _ (hx b c)
  have hq (c : J) : Q c ∈ U := U.sum_mem fun b _ => U.smul_mem _ (hx b c)
  have hM : M ∈ U := by
    unfold M
    rw [sum_leftFamily]
    exact U.sum_mem fun b _ => U.smul_mem _ (hp b)
  let B : Slice J K →ₗ[K] J × J × J → K := LinearMap.pi fun acd =>
    (LinearMap.proj (acd.1, acd.2.2)).comp (g.flip (Q acd.2.1))
  let C : Slice J K →ₗ[K] J × J × J → K := LinearMap.pi fun abd =>
    (LinearMap.proj (abd.1, abd.2.2)).comp (g (P abd.2.1))
  obtain ⟨ep, hp'⟩ := span_of_rows U hu P hp (matB F) hb B
    (fun b => funext fun acd => congrFun (hg b acd.2.1) (acd.1, acd.2.2))
  obtain ⟨eq, hq'⟩ := span_of_rows U hu Q hq (matC F) hc C
    (fun c => funext fun abd => congrFun (hg abd.2.1 c) (abd.1, abd.2.2))
  have hl (X : Slice J K) (h : X ∈ U) : g M X = X := by
    rw [← eq] at h
    refine LinearMap.eqOn_span (f := g M) (g := LinearMap.id) ?_ h
    rintro _ ⟨c, rfl⟩
    change g.flip (rightFamily F s c) (evalBC F s t) = rightFamily F s c
    rw [sum_leftFamily, map_sum]
    simp only [map_smul, LinearMap.flip_apply, hg]
    rfl
  have hr (X : Slice J K) (h : X ∈ U) : g X M = X := by
    rw [← ep] at h
    refine LinearMap.eqOn_span (f := g.flip M) (g := LinearMap.id) ?_ h
    rintro _ ⟨b, rfl⟩
    change g (leftFamily F t b) (evalBC F s t) = leftFamily F t b
    rw [sum_rightFamily, map_sum]
    simp only [map_smul, hg]
    rfl
  exact ⟨hp', hq', fun b c => hl _ (hx b c), fun b c => hr _ (hx b c),
    fun b c => (symmetric_of_unit U hu g M hM hm hl hr (hq c) (hp b)).trans (hg b c)⟩

section Recovery

variable [DecidableEq J]

/-- The additional row or column indexed by `none` takes the specified
linear combination of the original rows or columns. -/
def extraWeight (s : J → K) : Option J → J → K
  | none => s
  | some b => fun x => if x = b then 1 else 0

def augmented (F : Blocks J K) (s t : J → K) :
    Matrix (J × Option J) (Option J × J) K :=
  Matrix.of fun ab cd => contract F (extraWeight s ab.2) (extraWeight t cd.1) ab.1 cd.2

/-- Taking additional row and column combinations preserves the rank bound. -/
theorem rank_augmented (F : Blocks J K) (s t : J → K) :
    (augmented F s t).rank ≤ (matAB F).rank := by
  let S : Matrix (J × Option J) (J × J) K := Matrix.of fun ax ab =>
    if ab.1 = ax.1 then extraWeight s ax.2 ab.2 else 0
  let T : Matrix (J × J) (Option J × J) K := Matrix.of fun cd yd =>
    if cd.2 = yd.2 then extraWeight t yd.1 cd.1 else 0
  have he : augmented F s t = S * (matAB F * T) := by
    ext ⟨a,x⟩ ⟨y,d⟩
    simp [S, T, augmented, contract, Matrix.mul_apply, Fintype.sum_prod_type, matAB,
      ite_mul, mul_ite, mul_comm]
  rw [he]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

theorem augmented_left (F : Blocks J K) (s t : J → K) (a b d : J) :
    augmented F s t (a, some b) (none,d) = leftFamily F t b (a,d) := by
  simp [augmented, contract, extraWeight, leftFamily, block, matBC, Finset.sum_apply]

theorem augmented_right (F : Blocks J K) (s t : J → K) (a c d : J) :
    augmented F s t (a, none) (some c,d) = rightFamily F s c (a,d) := by
  simp [augmented, contract, extraWeight, rightFamily, block, matBC, Finset.sum_apply]

theorem augmented_block (F : Blocks J K) (s t : J → K) (a b c d : J) :
    augmented F s t (a, some b) (some c,d) = block F b c (a,d) := by
  simp [augmented, contract, extraWeight, block, matBC]

end Recovery

/-- The two coordinates of the restricted row times the inverse minor. -/
def coord₁ (M : Matrix J J K) (i j k l : J) (P : Slice J K) (a : J) : K :=
  (P (a,k) * M j l - P (a,l) * M j k) / minor M i j k l

def coord₂ (M : Matrix J J K) (i j k l : J) (P : Slice J K) (a : J) : K :=
  (M i k * P (a,l) - M i l * P (a,k)) / minor M i j k l

/-- Multiplication through the inverse of a two-by-two submatrix,
with all other entries of the inverse extended by zero. -/
def recover (M : Matrix J J K) (i j k l : J) :
    Slice J K →ₗ[K] Slice J K →ₗ[K] Slice J K :=
  LinearMap.mk₂ K (fun P Q ad =>
    coord₁ M i j k l P ad.1 * Q (i,ad.2) + coord₂ M i j k l P ad.1 * Q (j,ad.2))
    (by intros; funext ad; simp [coord₁, coord₂]; ring)
    (by intros; funext ad; simp [coord₁, coord₂]; ring)
    (by intros; funext ad; simp; ring)
    (by intros; funext ad; simp; ring)

theorem reconstruct [DecidableEq J] (F : Blocks J K) (s t : J → K) (i j k l : J)
    (hab : (matAB F).rank ≤ 2) (hd : minor (contract F s t) i j k l ≠ 0) (b c : J) :
    recover (contract F s t) i j k l (leftFamily F t b) (rightFamily F s c) = block F b c := by
  funext ⟨a,d⟩
  have he := interpolate (augmented F s t) ((rank_augmented F s t).trans hab)
    (i,none) (j,none) (a,some b) (none,k) (none,l) hd (some c,d)
  rw [augmented_block, augmented_left, augmented_left, augmented_right, augmented_right] at he
  exact he.symm

/-- A sum of two outer products has rank at most two. -/
theorem rank_two_products {m n : Type*} [Fintype n]
    (A : Matrix m n K) (u v : m → K) (w z : n → K)
    (h : ∀ x y, A x y = u x * w y + v x * z y) : A.rank ≤ 2 := by
  let L : Matrix m Bool K := Matrix.of fun x b => if b then u x else v x
  let R : Matrix Bool n K := Matrix.of fun b y => if b then w y else z y
  have he : A = L * R := by
    ext x y
    simp [Matrix.mul_apply, L, R, h]
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- Once the pivot is available, only B and C need lower rank bounds. -/
theorem propagate_with_contraction {J K : Type*} [Fintype J] [DecidableEq J] [Field K]
    (F : Blocks J K) (h : HasPivot F)
    (hab : (matAB F).rank ≤ 2) (hbc : (matBC F).rank ≤ 2)
    (hb : 2 ≤ (matB F).rank) (hc : 2 ≤ (matC F).rank) :
    (matA F).rank ≤ 2 ∧ (matB F).rank ≤ 2 ∧ (matC F).rank ≤ 2 ∧
    (matD F).rank ≤ 2 ∧ (matAC F).rank ≤ 2 := by
  obtain ⟨s, t, i, j, k, l, hd⟩ := h
  have hm : evalBC F s t ≠ 0 := by
    intro hz
    have he (a d : J) : contract F s t a d = 0 := congrFun hz (a,d)
    exact hd (by simp [minor, he])
  let M := contract F s t
  let X := evalBC F s t
  let u := coord₁ M i j k l
  let v := coord₂ M i j k l
  obtain ⟨hb', hc', hl, hr, hrev⟩ := two_sided F s t hbc hb hc hm
    (recover M i j k l) (reconstruct F s t i j k l hab hd)
  refine ⟨?_, hb', hc', ?_, ?_⟩
  · exact rank_two_products (matA F) (u X) (v X)
      (fun bcd => F bcd.1 bcd.2.1 i bcd.2.2)
      (fun bcd => F bcd.1 bcd.2.1 j bcd.2.2)
      (fun a bcd => congrFun (hl bcd.1 bcd.2.1).symm (a,bcd.2.2))
  · refine rank_two_products (matD F) (fun d => M i d) (fun d => M j d)
      (fun abc => u (block F abc.2.1 abc.2.2) abc.1)
      (fun abc => v (block F abc.2.1 abc.2.2) abc.1) ?_
    intro d abc
    rw [mul_comm (M i d), mul_comm (M j d)]
    exact congrFun (hr abc.2.1 abc.2.2).symm (abc.1,d)
  · exact rank_two_products (matAC F)
      (fun ac => u (rightFamily F s ac.2) ac.1)
      (fun ac => v (rightFamily F s ac.2) ac.1)
      (fun bd => leftFamily F t bd.1 (i,bd.2))
      (fun bd => leftFamily F t bd.1 (j,bd.2))
      (fun ac bd => congrFun (hrev bd.1 ac.2).symm (ac.1,bd.2))

/-- The four-block implication in the presence of a nonsingular pivot. -/
theorem propagate_of_pivot {J K : Type*} [Fintype J] [DecidableEq J] [Field K]
    (F : Blocks J K) (h : HasPivot F) : Propagates F :=
  fun hab hbc _ hb hc _ => propagate_with_contraction F h hab hbc hb hc

end TensorFlatteningTests.Sufficiency
