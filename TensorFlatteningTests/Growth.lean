module

public import TensorFlatteningTests.Small
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Defs

/-! Monotonicity and logarithmic growth as the dimensions and field vary. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset Asymptotics Filter

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {K L : Type*} [Field K] [Field L] {n : I → ℕ} {p : J → ℕ}

theorem lengths_mono (hn : ∀ i, 2 ≤ n i) (hp : ∀ j, 2 ≤ p j) (h4 : 4 ≤ Fintype.card I)
    (hd : Fintype.card I ≤ Fintype.card J) (hg : #(largeAxes n) ≤ #(largeAxes p)) :
    Lengths L p ⊆ Lengths K n := by
  obtain ⟨e,he⟩ := embed_marked (largeAxes n) (largeAxes p) hg hd
  intro k hk
  obtain ⟨X,hw,ht⟩ := (lengths_iff hp (h4.trans hd)).mp hk
  apply (lengths_iff hn h4).mpr
  exact ⟨_,hw.restrict e,fun i _ _ hi ij ir jr =>
    ht (mem_filter.mp (he i (mem_filter.mpr ⟨mem_univ _,hi⟩))).2
      (e.injective.ne ij) (e.injective.ne ir) (e.injective.ne jr)⟩

/-- More axes and more axes of dimension at least three cannot lower the minimum. -/
theorem minimum_mono (K L : Type*) [Field K] [Field L]
    (hn : ∀ i, 2 ≤ n i) (hp : ∀ j, 2 ≤ p j) (h4 : 4 ≤ Fintype.card I)
    (hd : Fintype.card I ≤ Fintype.card J) (hg : #(largeAxes n) ≤ #(largeAxes p)) :
    sInf (Lengths K n) ≤ sInf (Lengths L p) := by
  obtain ⟨_,ha,_⟩ := minimum_bounds K hn h4
  obtain ⟨_,hb,_⟩ := minimum_bounds L hp (h4.trans hd)
  rw [ha.csInf_eq, hb.csInf_eq]
  exact ha.2 (lengths_mono hn hp h4 hd hg hb.1)

theorem lengths_eq (hn : ∀ i, 2 ≤ n i) (hp : ∀ j, 2 ≤ p j) (h4 : 4 ≤ Fintype.card I)
    (hd : Fintype.card I = Fintype.card J) (hg : #(largeAxes n) = #(largeAxes p)) :
    Lengths K n = Lengths L p :=
  Set.Subset.antisymm (lengths_mono hp hn (h4.trans hd.le) hd.ge hg.ge)
    (lengths_mono hn hp h4 hd.le hg.le)

theorem universal_iff_strong {H : Type*} {X : I → H → Bool}
    (hn : ∀ i, 3 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    Detects K n X ↔ Strong X := by
  have hd : ∀ i, 2 ≤ n i := fun i => le_trans (by decide) (hn i)
  rw [Sufficiency.detects_iff_four_triple hd h4]
  refine ⟨?_,fun h => ⟨h.four,fun _ _ _ _ ij ir _ => h ij ir⟩⟩
  rintro ⟨w,t⟩
  have pair (i j s : I) (ij : i ≠ j) (is : i ≠ s) :
      ∃ a, X i a ≠ X j a ∧ X i a ≠ X s a := by
    by_cases h : j = s
    · obtain ⟨a,ha⟩ := Function.ne_iff.mp ((w.injective h4).ne ij)
      exact ⟨a,ha,h ▸ ha⟩
    exact t (hn i) ij is h
  intro i j r s ij rs
  by_cases ri : r = i
  · subst r; exact pair i j s ij rs
  by_cases rj : r = j
  · subst r; exact (pair j i s ij.symm rs).imp fun _ h => ⟨h.1.symm,h.2⟩
  by_cases si : s = i
  · subst s; exact (pair i j r ij rs.symm).imp fun _ h => ⟨h.1,h.2.symm⟩
  by_cases sj : s = j
  · subst s; exact (pair j i r ij.symm rs.symm).imp fun _ h => ⟨h.1.symm,h.2.symm⟩
  exact w ij rs ri rj si sj

/-- Both constants are independent of the fields and dimensions. -/
theorem real_log_bounds (K : Type*) [Field K] (hn : ∀ i, 2 ≤ n i) (h4 : 4 ≤ Fintype.card I) :
    Real.logb 2 (Fintype.card I) ≤ ((sInf (Lengths K n) : ℕ) : ℝ) ∧
    ((sInf (Lengths K n) : ℕ) : ℝ) ≤ 10 * Real.logb 2 (Fintype.card I) := by
  obtain ⟨k,hk,hmin,hmax⟩ := minimum_bounds K hn h4
  rw [hk.csInf_eq]
  have hp := Nat.clog_pos (by decide : 1 < 2) (show 1 < Fintype.card I - 2 by omega)
  have hm : Nat.clog 2 (Fintype.card I) ≤ k := by omega
  have hM : k ≤ 5 * Nat.clog 2 (Fintype.card I) := by omega
  have he : ⌈Real.logb 2 (Fintype.card I)⌉₊ = Nat.clog 2 (Fintype.card I) := by
    simpa using Real.natCeil_logb_natCast 2 (Fintype.card I)
  have h₁ : 1 ≤ Real.logb 2 (Fintype.card I) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ Fintype.card I by exact_mod_cast (by omega : 2 ≤ Fintype.card I))
    rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h
  constructor
  · refine (Nat.le_ceil _).trans ?_
    rw [he]
    exact_mod_cast hm
  have hc := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 (Fintype.card I) by linarith)
  rw [he] at hc
  have hu : (k:ℝ) ≤ 5 * Nat.clog 2 (Fintype.card I) := by exact_mod_cast hM
  linarith

theorem minimum_theta (F : ℕ → Type*) [∀ d, Field (F d)] (n : (d : ℕ) → Fin d → ℕ)
    (hn : ∀ d, 4 ≤ d → ∀ i, 2 ≤ n d i) :
    (fun d => ((sInf (Lengths (F d) (n d)) : ℕ) : ℝ)) =Θ[atTop] (fun d => Real.logb 2 (d : ℝ)) := by
  have h (d) (hd : 4 ≤ d) := real_log_bounds (F d) (hn d hd) (by simpa)
  constructor
  · refine isBigO_iff.mpr ⟨10,(eventually_ge_atTop 4).mono ?_⟩
    intro d hd
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (by simpa using (h d hd).2 :
      ((sInf (Lengths (F d) (n d)) : ℕ) : ℝ) ≤ 10 * Real.logb 2 (d:ℝ)).trans
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by norm_num))
  refine isBigO_iff.mpr ⟨1,(eventually_ge_atTop 4).mono ?_⟩
  intro d hd
  have hpos := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hpos,one_mul]
  simpa using (h d hd).1

end TensorFlatteningTests
