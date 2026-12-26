module

public import TensorFlatteningTests.Labels
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pi.Basic

/-! Greedy selection of binary linear forms. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

abbrev Bits (m : ℕ) := Fin m → ZMod 2

variable {m : ℕ}

def parityForm (a x : Bits m) : ZMod 2 := ∑ i, a i * x i

def score (p : Bits m × Bits m) (a : Bits m) : ZMod 2 × ZMod 2 :=
  (parityForm a p.1, parityForm a p.2)

theorem score_add (p : Bits m × Bits m) (a b : Bits m) :
    score p (a + b) = score p a + score p b := by
  ext <;> simp [score, parityForm, add_mul, sum_add_distrib]

theorem score_one {p : Bits m × Bits m} (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ a, score p a = (1,1) := by
  have hit (x : Bits m) (hx : x ≠ 0) : ∃ a, parityForm a x = 1 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have he : x i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) (x i) hi
    exact ⟨fun j => if j = i then 1 else 0, by simp [parityForm,ite_mul,he]⟩
  obtain ⟨a,ha⟩ := hit p.1 hp.1
  obtain ⟨b,hb⟩ := hit p.2 hp.2
  by_cases h : parityForm a p.2 = 1
  · exact ⟨a,Prod.ext ha h⟩
  by_cases g : parityForm b p.1 = 1
  · exact ⟨b,Prod.ext g hb⟩
  have zero : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  exact ⟨a+b, by rw [score_add]; simp [score, ha, hb, zero _ h, zero _ g]⟩

/-- Translation embeds every fibre in the fibre at (1,1). -/
theorem quarter {p : Bits m × Bits m} (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    Fintype.card (Bits m) ≤ 4 * #{a | score p a = (1,1)} := by
  obtain ⟨w, hw⟩ := score_one hp
  let y := score p
  let f (v : ZMod 2 × ZMod 2) := univ.filter fun a => y a = v
  have hf (v : ZMod 2 × ZMod 2) : #(f v) ≤ #(f (1,1)) := by
    by_cases hv : (f v).Nonempty
    · obtain ⟨b,hb⟩ := hv
      have hb' := (mem_filter.mp hb).2
      apply card_le_card_of_injOn (fun a => a + w - b)
      · intro a ha
        have ha' := (mem_filter.mp ha).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change score p _ = _
        apply add_right_cancel (b := score p b)
        rw [← score_add, sub_add_cancel, score_add, hw, add_comm]
        exact congrArg ((1,1) + ·) (ha'.trans hb'.symm)
      exact fun _ _ _ _ he => add_right_cancel (sub_left_inj.mp he)
    simp [not_nonempty_iff_eq_empty.mp hv]
  have hu : univ = univ.biUnion f := by
    ext a
    exact iff_of_true (mem_univ _) (mem_biUnion.mpr ⟨y a,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  calc
    Fintype.card (Bits m) = #(univ.biUnion f) := by rw [←hu,card_univ]
    _ ≤ ∑ v, #(f v) := card_biUnion_le
    _ ≤ ∑ _v : ZMod 2 × ZMod 2, #(f (1,1)) := sum_le_sum (fun v _ => hf v)
    _ = _ := by simp [f,y,ZMod.card]

theorem shrink (S : Finset (Bits m × Bits m))
    (hne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ a, 4 * #{p ∈ S | score p a ≠ (1,1)} ≤ 3 * #S := by
  have h (p) (hp : p ∈ S) :
      4 * #{a | score p a ≠ (1,1)} ≤ 3 * Fintype.card (Bits m) := by
    have h₁ := quarter (hne p hp)
    have h₂ := card_filter_add_card_filter_not (s := univ) (fun a => score p a = (1,1))
    rw [card_univ] at h₂
    change 4 * #{a | ¬ score p a = (1,1)} ≤ _
    omega
  have hall : ∑ a, 4 * #{p ∈ S | score p a ≠ (1,1)} ≤ ∑ _a : Bits m, 3 * #S := by
    calc
      _ = ∑ p ∈ S, 4 * #{a | score p a ≠ (1,1)} := by
        simp only [card_filter, mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _p ∈ S, 3 * Fintype.card (Bits m) := sum_le_sum h
      _ = _ := by simp; ring
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hall
  exact ⟨a,ha⟩

/-- After k greedy choices only a fraction at most (3/4)^k remains. -/
theorem greedy (k : ℕ) (S : Finset (Bits m × Bits m))
    (hne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ c : Fin k → Bits m,
      4 ^ k * #{p ∈ S | ∀ a, score p (c a) ≠ (1,1)} ≤ 3 ^ k * #S := by
  induction k generalizing S with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := shrink S hne
    let R := S.filter fun p => score p a ≠ (1,1)
    obtain ⟨c,hc⟩ := ih R (fun p hp => hne p (mem_filter.mp hp).1)
    refine ⟨Fin.cons a c, ?_⟩
    have he : {p ∈ S | ∀ i, score p ((Fin.cons a c : Fin (k+1) → Bits m) i) ≠ (1,1)} =
        {p ∈ R | ∀ i, score p (c i) ≠ (1,1)} := by
      ext
      simp [R,Fin.forall_fin_succ,and_assoc]
    rw [he, pow_succ, pow_succ]
    change 4 * #R ≤ _ at ha
    refine le_trans ?_ (Nat.mul_le_mul_left (3^k) ha |>.trans_eq (mul_assoc _ _ _).symm)
    rw [mul_comm (4^k), mul_assoc, mul_left_comm (3^k)]
    exact Nat.mul_le_mul_left 4 hc

theorem parity_cover {k : ℕ} (hm : 2 ≤ m)
    (hk : 3 ^ k * (2 ^ m - 1)^2 < 2 * 4 ^ k) :
    ∃ c : Fin k → Bits m, ∀ x y : Bits m, x ≠ 0 → y ≠ 0 →
      ∃ i, score (x,y) (c i) = (1,1) := by
  let A : Finset (Bits m) := univ.erase 0
  have ha : #A = 2 ^ m - 1 := by simp [A, Bits, ZMod.card]
  obtain ⟨c,hc⟩ := greedy k (A ×ˢ A) (by simp [A])
  let R := {p ∈ A ×ˢ A | ∀ i, score p (c i) ≠ (1,1)}
  rw [card_product,ha,← pow_two] at hc
  have hr : #R < 2 := Nat.lt_of_mul_lt_mul_left (hc.trans_lt (hk.trans_eq (mul_comm _ _)))
  refine ⟨c, ?_⟩
  intro x y hx hy
  by_contra! h
  have hp : (x,y) ∈ R := by simp [R,A,hx,hy,h]
  have eq {z w : Bits m} (hz : z ≠ 0) (hw : w ≠ 0)
      (hn : ∀ i, score (z,w) (c i) ≠ (1,1)) : (x,y) = (z,w) := by
    apply card_le_one.mp (by omega : #R ≤ 1) _ hp _
    simp [R,A,hz,hw,hn]
  have hxy : x = y := congrArg Prod.fst (eq hy hx (by
    intro i he
    exact h i (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))))
  subst y
  have hn : 1 < #A := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    rw [ha]
    omega
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp hn
  have same (v) (hv : v ∈ A) : x = v := congrArg Prod.snd (eq hx (mem_erase.mp hv).1 (by
    intro i he
    have hh := congrArg Prod.fst he
    exact h i (Prod.ext hh hh)))
  exact ne ((same z hz).symm.trans (same w hw))

theorem parity_strong {I : Type*} [Fintype I] {k : ℕ} (hm : 2 ≤ m)
    (hd : Fintype.card I ≤ 2 ^ m) (hk : 3 ^ k * (2 ^ m - 1)^2 < 2 * 4 ^ k) :
    ∃ X : I → Fin k → Bool, Strong X := by
  obtain ⟨c,hc⟩ := parity_cover hm hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Bits m) by simpa [Bits,ZMod.card])
  let X (x : I) (a : Fin k) := decide (parityForm (c a) (e x) = 1)
  have sep (i j : I) (a : Fin k) (h : parityForm (c a) (e i - e j) = 1) :
      X i a ≠ X j a := by
    have hsub : parityForm (c a) (e i) - parityForm (c a) (e j) = 1 := by
      simpa [parityForm, mul_sub, sum_sub_distrib] using h
    exact (show ∀ u v : ZMod 2, u - v = 1 → decide (u = 1) ≠ decide (v = 1)
      by decide) _ _ hsub
  refine ⟨X, ?_⟩
  intro i j r s ij rs
  obtain ⟨a,ha⟩ := hc (e i - e j) (e r - e s)
    (sub_ne_zero.mpr (e.injective.ne ij)) (sub_ne_zero.mpr (e.injective.ne rs))
  exact ⟨a,sep i j a (congrArg Prod.fst ha),sep r s a (congrArg Prod.snd ha)⟩

theorem five_bits (hm : 2 ≤ m) :
    3 ^ (5 * m - 2) * (2 ^ m - 1)^2 < 2 * 4 ^ (5 * m - 2) := by
  have h : 3 ^ (5 * m) * (2 ^ m)^2 < 4 ^ (5 * m) := by
    rw [← pow_mul 2 m, mul_comm m 2, pow_mul, pow_mul, ← mul_pow, pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have he : 5 * m = 5 * m - 2 + 2 := by omega
  rw [he, pow_add, pow_add] at h
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.sub_le (2^m) 1) 2)) ?_
  rw [mul_right_comm] at h
  omega

end TensorFlatteningTests
