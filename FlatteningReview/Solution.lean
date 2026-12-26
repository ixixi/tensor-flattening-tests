module

public import TensorFlatteningTests

/-! # Universal tests for rank at most two across all tensor flattenings

Each column of X gives one cut. A list of tests must work before one knows
the tensor. Theorem 1.1 reduces this matrix rank problem to two separation
conditions on X. Theorems 1.3 and 1.4 give uniform bounds and an exact
threshold. Ranks here are matrix ranks over the given field.
-/

@[expose] public section
namespace FlatteningReview
open Finset Asymptotics Filter

variable {I H : Type*} {K : Type*} [Field K] {n : I → ℕ} {X : I → H → Bool}

/-- A tensor is an array with one coordinate for each axis. -/
abbrev Tensor (K : Type*) (n : I → ℕ) := ((i : I) → Fin (n i)) → K

/-- Partial indices on the side of a cut labelled by b. -/
abbrev Side (n : I → ℕ) (c : I → Bool) (b : Bool) :=
  (i : {i // c i = b}) → Fin (n i)

/-- Flattening along c. The true side gives the rows and the false side the columns. -/
def flat (T : Tensor K n) (c : I → Bool) : Matrix (Side n c true) (Side n c false) K :=
  Matrix.of (fun x y => T (fun i => if h : c i = true then x ⟨i, h⟩ else y ⟨i, by simpa using h⟩))

/-- Condition W. One column must split both of any two disjoint pairs. -/
def Four (X : I → H → Bool) : Prop :=
  ∀ ⦃i j r s : I⦄, i ≠ j → r ≠ s → r ≠ i → r ≠ j → s ≠ i → s ≠ j →
    ∃ a, X i a ≠ X j a ∧ X r a ≠ X s a

/-- Condition T. An axis of dimension at least three must be separated from any two others. -/
def Triple (n : I → ℕ) (X : I → H → Bool) : Prop :=
  ∀ ⦃i j r : I⦄, 3 ≤ n i → i ≠ j → i ≠ r → j ≠ r →
    ∃ a, X i a ≠ X j a ∧ X i a ≠ X r a

/-- Condition S. The two pairs may share one or both endpoints. -/
def Strong (X : I → H → Bool) : Prop :=
  ∀ ⦃i j r s : I⦄, i ≠ j → r ≠ s → ∃ a, X i a ≠ X j a ∧ X r a ≠ X s a

/-- The split ij|rs occurs on these four axes. -/
def Split (X : I → H → Bool) (i j r s : I) : Prop :=
  ∃ a, X i a = X j a ∧ X r a = X s a ∧ X i a ≠ X r a

/-- Lemma 1.2. W asks for at least two of the three balanced splits on each quartet. -/
theorem balanced_splits (X : I → H → Bool) :
    Four X ↔ ∀ ⦃i j r s⦄, i ≠ j → r ≠ s → r ≠ i → r ≠ j → s ≠ i → s ≠ j →
      (Split X i j r s ∧ Split X i r j s) ∨
      (Split X i j r s ∧ Split X i s j r) ∨
      (Split X i r j s ∧ Split X i s j r) := by
  exact TensorFlatteningTests.four_iff_quartets X

/-- Indicator of a fixed coordinate value. -/
def indicator (K : Type*) [Field K] (i : I) (a : ℕ) : Tensor K n :=
  fun x => if (x i).val = a then 1 else 0

/-- The diagonal on symbols zero and one along axes i and j. -/
def bell (K : Type*) [Field K] (i j : I) : Tensor K n :=
  indicator K i 0 * indicator K j 0 + indicator K i 1 * indicator K j 1

/-- The witness supported on triples 000, 110, 201 in coordinates i, j, r. -/
def tripleMask (K : Type*) [Field K] (i j r : I) : Tensor K n :=
  bell K i j * indicator K r 0 + indicator K i 2 * indicator K j 0 * indicator K r 1

variable [Fintype I] [DecidableEq I]

/-- All tested matrices have rank at most two. -/
def Pass (X : I → H → Bool) (T : Tensor K n) : Prop :=
  ∀ a, (flat T (fun i => X i a)).rank ≤ 2

/-- Universality for pairwise differences in every set of tensors. -/
def Detects (K : Type*) [Field K] (n : I → ℕ) (X : I → H → Bool) : Prop :=
  ∀ S : Set (Tensor K n), (∀ A ∈ S, ∀ B ∈ S, Pass X (A - B)) →
    ∀ A ∈ S, ∀ B ∈ S, ∀ c, (flat (A - B) c).rank ≤ 2

/-- Theorem 1.1 and Lemma 2.1. Single tensors and all pairwise differences
give the same criterion, also equivalent to detecting the two witness families. -/
theorem universal_tests (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    ((∀ T : Tensor K n, Pass X T → ∀ c, (flat T c).rank ≤ 2) ↔ Detects K n X) ∧
    (Detects K n X ↔ Four X ∧ Triple n X) ∧
    (Detects K n X ↔
      (∀ ⦃i j r s : I⦄, i ≠ j → r ≠ s → r ≠ i → r ≠ j → s ≠ i → s ≠ j →
        ∃ a, 2 < (flat (n := n) (bell K i j * bell K r s) (fun l => X l a)).rank) ∧
      (∀ ⦃i j r : I⦄, 3 ≤ n i → i ≠ j → i ≠ r → j ≠ r →
        ∃ a, 2 < (flat (n := n) (tripleMask K i j r) (fun l => X l a)).rank)) := by
  exact ⟨(TensorFlatteningTests.detects_iff (X := X) (K := K) (n := n)).symm,
    TensorFlatteningTests.Sufficiency.detects_iff_four_triple (K := K) (X := X) hd h4,
    TensorFlatteningTests.Sufficiency.detects_iff_hits (K := K) (X := X) hd h4⟩

/-- Section 2. The exact criteria when there are two or three axes. -/
theorem boundary_tests (hn : ∀ i, 2 ≤ n i) :
    (Fintype.card I = 2 → (Detects K n X ↔ (∃ i, n i ≤ 2) ∨ ∃ a i j, X i a ≠ X j a)) ∧
    (Fintype.card I = 3 → (Detects K n X ↔ Triple n X)) := by
  exact ⟨fun h => TensorFlatteningTests.detects_two (K := K) (X := X) h hn,
    fun h => TensorFlatteningTests.detects_three (K := K) (X := X) h hn⟩

/-- Proposition 4.1. Two good cuts propagate to every Boolean combination
when all four blocks have rank at least two against their complements. -/
theorem crossing (T : Tensor K n) (hd : ∀ i, 2 ≤ n i) :
    ∀ c d : I → Bool, (flat T c).rank ≤ 2 → (flat T d).rank ≤ 2 →
      (∀ u v : Bool, 2 ≤ (flat T (fun i => (c i == u) && (d i == v))).rank) →
      ∀ op : Bool → Bool → Bool, (flat T (fun i => op (c i) (d i))).rank ≤ 2 := by
  exact TensorFlatteningTests.Sufficiency.cross_rank T (TensorFlatteningTests.base hd)

/-- Axes whose single-axis flattening has rank at least two. -/
noncomputable def active (T : Tensor K n) : Finset I := by
  classical
  exact univ.filter (fun i => 2 ≤ (flat T (fun j => decide (j = i))).rank)

/-- Proposition 5.2. Four active axes make W sufficient for this tensor. -/
theorem four_active (T : Tensor K n) (hd : ∀ i, 2 ≤ n i) (hw : Four X)
    (hp : Pass X T) (hj : 4 ≤ #(active T)) (c : I → Bool) : (flat T c).rank ≤ 2 := by
  have he : active T = TensorFlatteningTests.Sufficiency.activeAxes T := by
    ext i
    rw [TensorFlatteningTests.Sufficiency.mem_active]
    simp only [active, mem_filter, mem_univ, true_and]
    rfl
  rw [he] at hj
  exact TensorFlatteningTests.Sufficiency.four_active (T := T) (X := X)
    (TensorFlatteningTests.base hd) hw hp hj c

/-- Feasible lengths, counting nonconstant columns and allowing repetitions. -/
def Lengths (K : Type*) [Field K] (n : I → ℕ) : Set ℕ :=
  {k | ∃ X : I → Fin k → Bool, Detects K n X ∧ ∀ a, ∃ i j, X i a ≠ X j a}

/-- Theorem 1.3. The minimum exists and obeys explicit logarithmic bounds. -/
theorem logarithmic_bounds (K : Type*) [Field K] (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    ∃ k, IsLeast (Lengths K n) k ∧
      Nat.clog 2 (Fintype.card I) + Nat.clog 2 (Fintype.card I - 2) - 1 ≤ k ∧
      k ≤ 5 * Nat.clog 2 (Fintype.card I) - 2 := by
  exact TensorFlatteningTests.minimum_bounds K hd h4

/-- Theorem 1.3. The stronger lower bound when every dimension is at least three. -/
theorem large_dimensions (K : Type*) [Field K] (hd : ∀ i, 3 ≤ n i) (h4 : 4 ≤ Fintype.card I)
    {k : ℕ} (hk : k ∈ Lengths K n) : 2 * Nat.clog 2 (Fintype.card I) - 1 ≤ k := by
  obtain ⟨Y,hy,_⟩ := hk
  have h := (TensorFlatteningTests.universal_iff_strong (K := K) (X := Y) hd h4).mp hy
  simpa using h.log_lower h4

/-- Theorem 1.3. Increasing the two axis counts cannot shorten the minimum.
Applying both directions at equal counts gives independence of the other data. -/
theorem monotonicity {J : Type*} [Fintype J] [DecidableEq J] {p : J → ℕ}
    (K L : Type*) [Field K] [Field L] (hn : ∀ i, 2 ≤ n i) (hp : ∀ j, 2 ≤ p j)
    (h4 : 4 ≤ Fintype.card I) (hd : Fintype.card I ≤ Fintype.card J)
    (hg : #{i | 3 ≤ n i} ≤ #{j | 3 ≤ p j}) : sInf (Lengths K n) ≤ sInf (Lengths L p) := by
  exact TensorFlatteningTests.minimum_mono K L hn hp h4 hd hg

/-- Theorem 1.3. A single list works over all fields and dimensions. -/
theorem common_list (h4 : 4 ≤ Fintype.card I) :
    ∃ Y : I → Fin (5 * Nat.clog 2 (Fintype.card I) - 2) → Bool, Strong Y ∧
      (∀ a, ∃ i j, Y i a ≠ Y j a) ∧
      ∀ (L : Type*) [Field L] (p : I → ℕ), (∀ i, 2 ≤ p i) → Detects L p Y := by
  exact TensorFlatteningTests.uniform_logarithmic h4

/-- Theorem 1.3. Fields and dimensions may vary with the number of axes. -/
theorem growth (F : ℕ → Type*) [∀ d, Field (F d)] (p : (d : ℕ) → Fin d → ℕ)
    (hn : ∀ d, 4 ≤ d → ∀ i, 2 ≤ p d i) :
    (fun d => ((sInf (Lengths (F d) (p d)) : ℕ) : ℝ)) =Θ[atTop] (fun d => Real.logb 2 (d : ℝ)) := by
  exact TensorFlatteningTests.minimum_theta F p hn

/-- Theorem 1.4. A sharp threshold, with a common list below the threshold
and a minimum of exactly fifteen at 64 axes. -/
theorem fifteen (K : Type*) [Field K] (hd : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    (15 ∈ Lengths K n ↔ Fintype.card I ≤ 64) ∧
    (Fintype.card I ≤ 64 → ∃ Y : I → Fin 15 → Bool, Strong Y ∧ (∀ a, ∃ i j, Y i a ≠ Y j a) ∧
      ∀ (L : Type*) [Field L] (p : I → ℕ), (∀ i, 2 ≤ p i) → Detects L p Y) ∧
    (Fintype.card I = 64 → IsLeast (Lengths K n) 15) ∧
    (65 ≤ Fintype.card I → ∀ k ∈ Lengths K n, 16 ≤ k) := by
  have iff15 := TensorFlatteningTests.Sufficiency.nonconstant_fifteen K hd h4 (Fintype.card_fin 15)
  refine ⟨iff15, fun h => TensorFlatteningTests.Sufficiency.uniform_fifteen h4 h (Fintype.card_fin 15), ?_, ?_⟩
  · intro he
    refine ⟨iff15.mpr he.le, ?_⟩
    rintro k ⟨Y,hy,_⟩
    simpa using (TensorFlatteningTests.Detects.lower (K := K) (X := Y) hy hd).1 he.ge
  · rintro he k ⟨Y,hy,_⟩
    simpa using (TensorFlatteningTests.Detects.lower (K := K) (X := Y) hy hd).2 he

/-- Proposition 7.2. The exact minimum through eight axes, with g large axes. -/
theorem small_minimum (K : Type*) [Field K] (hn : ∀ i, 2 ≤ n i)
    (hd : 4 ≤ Fintype.card I) (hu : Fintype.card I ≤ 8) :
    let d := Fintype.card I
    let g := #{i | 3 ≤ n i}
    IsLeast (Lengths K n)
      (if d = 4 then if g = 0 then 2 else 3
       else if d ≤ 6 ∧ g = 0 then 4
       else if (d = 5 ∧ g ≤ 4) ∨ (d = 6 ∧ g ≤ 2) then 5
       else 6) := by
  exact TensorFlatteningTests.small_minimum K hn hd hu

omit [DecidableEq I] in
/-- Theorem 8.1. With fifteen tests, W and S have the same sharp threshold. -/
theorem separation_threshold [Fintype H] (hn : Fintype.card H = 15) :
    ((∃ Y : I → H → Bool, Four Y) ↔ Fintype.card I ≤ 64) ∧
    ((∃ Y : I → H → Bool, Strong Y) ↔ Fintype.card I ≤ 64) := by
  exact TensorFlatteningTests.fifteen_iff I H hn

omit [DecidableEq I] in
/-- Theorem 8.1. W alone gives both impossibility bounds. -/
theorem capacities [Fintype H] (hw : Four X) :
    (Fintype.card H ≤ 15 → Fintype.card I ≤ 64) ∧ (Fintype.card H ≤ 14 → Fintype.card I ≤ 63) := by
  exact ⟨TensorFlatteningTests.Four.max_rows (X := X) hw,
    TensorFlatteningTests.Four.max_rows14 (X := X) hw⟩

/-- Hamming distance between two rows. -/
def distance [Fintype H] (X : I → H → Bool) (i j : I) := #{a | X i a ≠ X j a}

omit [DecidableEq I] in
/-- Theorem 8.4. The distance bound for all lengths from 14 onwards. -/
theorem distance_bound (k : ℕ) (Y : I → Fin (14 + k) → Bool)
    (hm : ∀ i j, i ≠ j → 6 ≤ distance Y i j) : Fintype.card I ≤ 64 * 2 ^ k := by
  exact TensorFlatteningTests.distance_max k Y hm

/-- Theorem 8.4. Sharpness for 14, 15, 16 columns. The first and last
witnesses below fail W and are not closed under addition modulo two. -/
theorem distance_witnesses :
    (∃ Y : Fin 8 × Fin 8 → Fin 14 → Bool, (∀ i j, i ≠ j → 6 ≤ distance Y i j) ∧
      distance Y (0,0) (0,1) = 6 ∧ ¬Four Y ∧ (∀ i, ∃ k, Y i k ≠ (Y (0,1) k ^^ Y (0,2) k)) ∧
      ∀ i, #{j | distance Y i j = 6} = 42 ∧ #{j | distance Y i j = 8} = 7 ∧
        #{j | distance Y i j = 10} = 14) ∧
    (∃ Y : Fin 16 × Fin 8 → Fin 15 → Bool, ∀ i j, i ≠ j → 6 ≤ distance Y i j) ∧
    (∃ Y : Fin 32 × Fin 8 → Fin 16 → Bool, ∀ i j, i ≠ j → 6 ≤ distance Y i j) ∧
    (∃ Y : Fin 65 → Fin 15 → Bool, (∀ i j, i ≠ j → 6 ≤ distance Y i j) ∧
      distance Y 0 1 = 6 ∧ ¬Four Y ∧ (∀ i, ∃ k, Y i k ≠ (Y 1 k ^^ Y 2 k))) := by
  open TensorFlatteningTests in
    exact ⟨⟨code14, code14_distance, six_attained.2.2.1, short_fail.1, short_nonlinear.1, short14_profile⟩,
      ⟨code15, code15_distance⟩, ⟨code16, code16_distance⟩,
      ⟨code65, code65_distance, six_attained.2.2.2, short_fail.2, short_nonlinear.2⟩⟩

end FlatteningReview
