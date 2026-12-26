module

public import TensorFlatteningTests.Logarithmic

/-! Bounds on five rows, including a distinguished row of dimension at least three. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

/-- An embedding with a prescribed class of rows mapped into allowed positions. -/
theorem embed_marked {I J : Type*} [Fintype I] [Fintype J] (A : Finset I) (B : Finset J)
    (h : #A ≤ #B) (hd : Fintype.card I ≤ Fintype.card J) :
    ∃ f : I ↪ J, ∀ i ∈ A, f i ∈ B := by
  classical
  obtain ⟨C,hc,he⟩ := exists_subset_card_eq h
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card C by simp [he])
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(Aᶜ) ≤ Fintype.card ↥(Cᶜ) by simp [he]; omega)
  let f (i : I) : J := if hi : i ∈ A then g ⟨i,hi⟩ else t ⟨i,mem_compl.mpr hi⟩
  have hn (i : I) : f i ∈ C ↔ i ∈ A := by
    unfold f
    split
    · exact iff_of_true (Subtype.property _) ‹_›
    exact iff_of_false (mem_compl.mp (Subtype.property _)) ‹_›
  have hf : Function.Injective f := by
    intro i j e
    have hg : i ∈ A ↔ j ∈ A := by rw [← hn, ← hn, e]
    by_cases hi : i ∈ A
    · simpa [f,hi,hg.mp hi,Subtype.val_inj] using e
    simpa [f,hi,mt hg.mpr hi,Subtype.val_inj] using e
  exact ⟨⟨f,hf⟩,fun i hi => hc ((hn i).mpr hi)⟩

abbrev FourBits := Bool × Bool × Bool × Bool

def overlap (a b c d : FourBits) : Prop :=
  (a.1 ≠ b.1 ∧ c.1 ≠ d.1) ∨
  (a.2.1 ≠ b.2.1 ∧ c.2.1 ≠ d.2.1) ∨
  (a.2.2.1 ≠ b.2.2.1 ∧ c.2.2.1 ≠ d.2.2.1) ∨
  (a.2.2.2 ≠ b.2.2.2 ∧ c.2.2.2 ≠ d.2.2.2)

def zeroRow : FourBits := (false,false,false,false)

def threeMatchings (a b c : FourBits) :=
  overlap zeroRow a b c ∧ overlap zeroRow b a c ∧ overlap zeroRow c a b

/- All four remaining rows run independently through all sixteen words. -/
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem four_bit_exclusion :
    ∀ a b : FourBits, overlap zeroRow a zeroRow b →
    ∀ c : FourBits, threeMatchings a b c → overlap zeroRow a zeroRow c →
    overlap zeroRow b zeroRow c →
    ∀ d : FourBits, threeMatchings a b d → threeMatchings a c d → threeMatchings b c d →
    overlap zeroRow a zeroRow d → overlap zeroRow b zeroRow d → overlap zeroRow c zeroRow d →
    overlap a b c d → overlap a c b d → overlap a d b c → False := by
  unfold threeMatchings overlap
  decide +kernel

variable {I H : Type*} [Fintype I] {X : I → H → Bool} {n : I → ℕ}

theorem marked_five (hw : Four X) (ht : Triple n X) (hd : 5 ≤ Fintype.card I)
    {r : I} (hr : 3 ≤ n r) [Fintype H] : 5 ≤ Fintype.card H := by
  classical
  by_contra! hk
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card H ≤ Fintype.card (Fin 4) by simp; omega)
  obtain ⟨e,he⟩ := embed_marked ({0} : Finset (Fin 5)) {r} (by simp) (by simpa)
  have h0 : e 0 = r := mem_singleton.mp (he 0 (by simp))
  let Y (i : Fin 5) := Function.extend f (fun a => X (e i) a ^^ X r a) (fun _ => false)
  have hy (i j : Fin 5) (a : H) (h : X (e i) a ≠ X (e j) a) : Y i (f a) ≠ Y j (f a) := by
    simp [Y,f.injective.extend_apply,h]
  let z (i : Fin 5) : FourBits := (Y i 0,Y i 1,Y i 2,Y i 3)
  have hz : z 0 = zeroRow := by simp [z,Y,h0,Function.extend,zeroRow]
  have lift (i j k l : Fin 5) (h : ∃ a, X (e i) a ≠ X (e j) a ∧ X (e k) a ≠ X (e l) a) :
      overlap (z i) (z j) (z k) (z l) := by
    obtain ⟨a,ha,hb⟩ := h
    have H' : ∃ t, Y i t ≠ Y j t ∧ Y k t ≠ Y l t := ⟨f a,hy i j a ha,hy k l a hb⟩
    simpa [Fin.exists_fin_succ,z,overlap] using H'
  have W (i j k l : Fin 5) (ij : i ≠ j) (kl : k ≠ l) (ki : k ≠ i) (kj : k ≠ j)
      (li : l ≠ i) (lj : l ≠ j) := lift i j k l (hw.restrict e ij kl ki kj li lj)
  have T (i j : Fin 5) (hi : 0 ≠ i) (hj : 0 ≠ j) (ij : i ≠ j) :
      overlap zeroRow (z i) zeroRow (z j) := by
    rw [← hz]
    exact lift 0 i 0 j (ht (by rwa [h0]) (e.injective.ne hi) (e.injective.ne hj) (e.injective.ne ij))
  have V (i j k : Fin 5) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : threeMatchings (z i) (z j) (z k) := by
    unfold threeMatchings
    rw [← hz]
    exact ⟨W 0 i j k hi.symm jk hj ij.symm hk ik.symm,
      W 0 j i k hj.symm ik hi ij hk jk.symm, W 0 k i j hk.symm ij hi ik hj jk⟩
  apply four_bit_exclusion (z 1) (z 2) _ (z 3) _ _ _ (z 4) <;>
    first | apply T | apply V | apply W
  all_goals decide

/-- Four length-at-most-five words at mutual distance at least three
must realize a balanced split in every column. -/
theorem balanced_short [Fintype H] (hk : Fintype.card H ≤ 5) (x y z w : H → Bool)
    (hxy : 3 ≤ #{a | x a ≠ y a}) (hxz : 3 ≤ #{a | x a ≠ z a})
    (hxw : 3 ≤ #{a | x a ≠ w a}) (hyz : 3 ≤ #{a | y a ≠ z a})
    (hyw : 3 ≤ #{a | y a ≠ w a}) (hzw : 3 ≤ #{a | z a ≠ w a}) :
    ∀ a, w a = (x a ^^ y a ^^ z a) := by
  classical
  let D (p q : H → Bool) (a : H) := if p a ≠ q a then 1 else 0
  let F (a : H) := D x y a + D x z a + D x w a + D y z a + D y w a + D z w a
  have triangle (p q r : H → Bool) (a : 3 ≤ #{i | p i ≠ q i})
      (b : 3 ≤ #{i | p i ≠ r i}) (c : 3 ≤ #{i | q i ≠ r i}) :
      10 ≤ #{i | p i ≠ q i} + #{i | p i ≠ r i} + #{i | q i ≠ r i} := by
    have e := distance_identity (![p,q,r] : Fin 3 → H → Bool) 0 1 2
    change #{i | p i ≠ q i} + #{i | p i ≠ r i} + #{i | q i ≠ r i} = 2 * _ at e
    omega
  have low : 20 ≤ ∑ a, F a := by
    have t₁ := triangle x y z hxy hxz hyz
    have t₂ := triangle x y w hxy hxw hyw
    have t₃ := triangle x z w hxz hxw hzw
    have t₄ := triangle y z w hyz hyw hzw
    simp only [F,D,sum_add_distrib,sum_boole,Nat.cast_id]
    omega
  have upper (a) : F a ≤ 4 := by
    unfold F D
    cases x a <;> cases y a <;> cases z a <;> cases w a <;> decide
  intro a
  have ha : F a = 4 := by
    by_contra ne
    have h := sum_lt_sum (s := univ) (f := F) (g := fun _ => 4)
      (fun i _ => upper i) ⟨a,mem_univ _,(upper a).lt_of_ne ne⟩
    simp at h
    omega
  unfold F D at ha
  revert ha
  cases x a <;> cases y a <;> cases z a <;> cases w a <;> decide

def largeAxes (n : I → ℕ) : Finset I := {i | 3 ≤ n i}

/-- Three fixed rows exclude two possible fourth rows at distance three. -/
theorem three_anchors [Fintype H] (hw : Four X) (hd : 5 ≤ Fintype.card I)
    (A : Finset I) (ha : 3 ≤ #A) (hm : ∀ i ∈ A, ∀ j, i ≠ j → 3 ≤ #(diff X i j)) :
    6 ≤ Fintype.card H := by
  classical
  by_contra! hk
  obtain ⟨e,he⟩ := embed_marked ({0,1,2} : Finset (Fin 5)) A
    (by rw [show #({0,1,2} : Finset (Fin 5)) = 3 by decide]; exact ha) (by simpa)
  have g (i j : Fin 5) (hi : i ∈ ({0,1,2} : Finset (Fin 5))) (ij : i ≠ j) :=
    hm (e i) (he i hi) (e j) (e.injective.ne ij)
  have h (l : Fin 5) (il : 0 ≠ l) (jl : 1 ≠ l) (kl : 2 ≠ l) :=
    balanced_short (by omega) (X (e 0)) (X (e 1)) (X (e 2)) (X (e l))
      (g 0 1 (by decide) (by decide)) (g 0 2 (by decide) (by decide))
      (g 0 l (by decide) il) (g 1 2 (by decide) (by decide))
      (g 1 l (by decide) jl) (g 2 l (by decide) kl)
  apply (e.injective.ne (by decide : (3 : Fin 5) ≠ 4))
  apply hw.injective (by omega)
  funext a
  rw [h 3 (by decide) (by decide) (by decide),h 4 (by decide) (by decide) (by decide)]

theorem six_lower [Fintype H] (hw : Four X) (ht : Triple n X) (hd : 5 ≤ Fintype.card I)
    (hg : 7 ≤ Fintype.card I ∨ (6 ≤ Fintype.card I ∧ 3 ≤ #(largeAxes n)) ∨
      ∀ i, 3 ≤ n i) : 6 ≤ Fintype.card H := by
  have low (i j : I) (hij : i ≠ j)
      (h : 5 ≤ Fintype.card I - 2 + extra (n i) + extra (n j)) :
      3 ≤ #(diff X i j) := by
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (show 2^2 < _ from h) |>.trans_le (Nat.clog_le_of_le_pow
        (mixed_bound hw ht (by omega) hij))
  rcases hg with d | ⟨d,g⟩ | u
  · exact three_anchors hw hd univ (by simp; omega) (fun i _ j ij => low i j ij (by omega))
  · refine three_anchors hw hd _ g ?_
    intro i hi j ij
    apply low i j ij
    simp [extra,(mem_filter.mp hi).2]
    omega
  exact three_anchors hw hd univ (by simp; omega) (fun i _ j ij => low i j ij
    (by simp [extra,u]; omega))

end TensorFlatteningTests
