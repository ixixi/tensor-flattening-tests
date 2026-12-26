module

public import TensorFlatteningTests.Obstructions

/-! A three-axis obstruction sensitive to the dimension of one distinguished axis. -/

@[expose] public section

namespace TensorFlatteningTests

variable {I H : Type*} {K : Type*} [Field K] {n : I → ℕ}

def tripleMask (K : Type*) [Field K] (i j r : I) : Tensor K n :=
  bell K i j * indicator K r 0 + indicator K i 2 * indicator K j 0 * indicator K r 1

theorem triple_regroup (i j r : I) :
    tripleMask (n := n) K i j r =
    ((indicator K i 0 * indicator K r 0 + indicator K i 2 * indicator K r 1) *
      indicator K j 0 + indicator K i 1 * indicator K r 0 * indicator K j 1) := by
  unfold tripleMask bell
  ring

variable [Fintype I] [DecidableEq I]

theorem triple_small (hd : ∀ i, 2 ≤ n i) {c : I → Bool} {i j r : I}
    (h : c i = c j ∨ c i = c r) : (flat (n := n) (tripleMask K i j r) c).rank ≤ 2 := by
  rcases h with h|h
  · exact two_terms (base hd)
      ((bell_sep h).mul (indicator_sep c r 0))
      (((indicator_sep c i 2).mul (indicator_sep c j 0)).mul (indicator_sep c r 1))
  rw [triple_regroup]
  have hs : Separated (n := n) c
      (indicator K i 0 * indicator K r 0 + indicator K i 2 * indicator K r 1) :=
    separated_pair (K := K) c h (fun x y =>
      (if x = 0 then 1 else 0) * (if y = 0 then 1 else 0) +
      (if x = 2 then 1 else 0) * (if y = 1 then 1 else 0))
  exact two_terms (base hd) (hs.mul (indicator_sep c j 0))
    (((indicator_sep c i 1).mul (indicator_sep c r 0)).mul (indicator_sep c j 1))

theorem triple_large (hd : ∀ i, 2 ≤ n i) {i j r : I} (hi : 3 ≤ n i)
    (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) (c : I → Bool)
    (e1 : c i ≠ c j) (e2 : c i ≠ c r) :
    3 ≤ (flat (n := n) (tripleMask K i j r) c).rank := by
  let R (u : Fin 3) (a : I) : Fin (n a) :=
    if e : a = i then Fin.castLE (by rw [e]; exact hi) u else
      Fin.castLE (hd a) (if a = j then (if u = 1 then (1 : Fin 2) else 0)
        else (if u = 2 then 1 else 0))
  have he (u v : Fin 3) :
      (tripleMask K i j r) (stitch c (R u) (R v)) = if u = v then 1 else 0 := by
    have ej : c j = !(c i) := by cases hj : c i <;> cases hj' : c j <;> simp_all
    have er : c r = !(c i) := by cases hr : c i <;> cases hr' : c r <;> simp_all
    cases h1 : c i <;>
      simp [tripleMask, bell, indicator, stitch, R, ij.symm, ir.symm, jr.symm, ej, er, h1] <;>
      fin_cases u <;> fin_cases v <;> simp
  have h3 := rank_of_identity (base hd) (tripleMask K i j r) c R R he
  simp at h3
  omega

theorem triple_hit (hd : ∀ i, 2 ≤ n i) {i j r : I} (hi : 3 ≤ n i)
    (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) (c : I → Bool) :
    2 < (flat (n := n) (tripleMask K i j r) c).rank ↔ c i ≠ c j ∧ c i ≠ c r := by
  constructor
  · exact fun h => not_or.mp (fun he => (not_lt_of_ge (triple_small hd he)) h)
  rintro ⟨e1,e2⟩
  have := triple_large (K := K) hd hi ij ir jr c e1 e2
  omega

variable {X : I → H → Bool}

def Triple (n : I → ℕ) (X : I → H → Bool) : Prop :=
  ∀ ⦃i j r : I⦄, 3 ≤ n i → i ≠ j → i ≠ r → j ≠ r →
    ∃ a, X i a ≠ X j a ∧ X i a ≠ X r a

theorem Detects.triple (h : Detects K n X) (hd : ∀ i, 2 ≤ n i) : Triple n X := by
  intro i j r hi ij ir jr
  by_contra! hn
  have ht : Pass X (n := n) (tripleMask K i j r) := by
    intro a
    exact triple_small hd (c := fun l => X l a) (or_iff_not_imp_left.mpr (hn a))
  let c (a : I) := decide (a = i)
  have hc := triple_large (K := K) hd hi ij ir jr c
    (by simp [c, ij.symm]) (by simp [c, ir.symm])
  have hu := detects_iff.mp h _ ht c
  omega

end TensorFlatteningTests
