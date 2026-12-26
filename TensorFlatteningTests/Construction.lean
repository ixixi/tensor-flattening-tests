module

public import TensorFlatteningTests.Kernel
public import Mathlib.Algebra.BigOperators.Fin

/-! A construction on six input bits. The proof checks only the 64 potential
differences of inputs and the inner three-bit map. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

abbrev Digit := Bool × Bool
abbrev Message := Digit × Digit × Digit

def plus (x y : Digit) : Digit := (x.1 ^^ y.1, x.2 ^^ y.2)
def rot (x : Digit) : Digit := (x.2, x.1 ^^ x.2)
def zeroDigit : Digit := (false, false)

def outer (x : Message) : Fin 5 → Digit
  | 0 => x.1
  | 1 => x.2.2
  | 2 => plus x.1 (plus x.2.1 x.2.2)
  | 3 => plus x.1 (plus (rot x.2.1) (rot (rot x.2.2)))
  | 4 => plus x.1 (plus (rot (rot x.2.1)) (rot x.2.2))

def inner (x : Digit) : Fin 3 → Bool
  | 0 => x.1
  | 1 => x.2
  | 2 => x.1 ^^ x.2

def exampleCode (x : Message) (a : Fin 5 × Fin 3) : Bool := inner (outer x a.1) a.2

def delta (x y : Message) : Message :=
  (plus x.1 y.1, plus x.2.1 y.2.1, plus x.2.2 y.2.2)

private theorem plus_zero (x y : Digit) : plus x y = zeroDigit ↔ x = y := by
  revert x y
  decide

private theorem linear (x y : Message) (a : Fin 5) :
    outer (delta x y) a = plus (outer x a) (outer y a) := by
  have r : ∀ u v, rot (plus u v) = plus (rot u) (rot v) := by decide
  have p : ∀ u v w z, plus (plus u v) (plus w z) = plus (plus u w) (plus v z) := by decide
  match a with
  | 0 | 1 => rfl
  | 2 | 3 | 4 =>
    simp only [outer, delta, r]
    conv => lhs; rhs; rw [p]
    exact p _ _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem outer_weight (x : Message) (hx : x ≠ (zeroDigit, zeroDigit, zeroDigit)) :
    3 ≤ #{a | outer x a ≠ zeroDigit} := by
  rw [card_filter, Fin.sum_univ_five]
  revert x
  decide

theorem outer_distance {x y : Message} (ne : x ≠ y) :
    3 ≤ #{a | outer x a ≠ outer y a} := by
  have hn : delta x y ≠ (zeroDigit, zeroDigit, zeroDigit) := by
    intro eq
    obtain ⟨h1,h23⟩ := Prod.mk.inj eq
    obtain ⟨h2,h3⟩ := Prod.mk.inj h23
    exact ne (Prod.ext ((plus_zero _ _).mp h1) (Prod.ext ((plus_zero _ _).mp h2) ((plus_zero _ _).mp h3)))
  simpa only [linear, ne_eq, plus_zero] using outer_weight (delta x y) hn

theorem inner_intersects : ∀ x y z w : Digit, x ≠ y → z ≠ w →
    ∃ a, inner x a ≠ inner y a ∧ inner z a ≠ inner w a := by decide

theorem example_strong : Strong exampleCode := by
  intro i j r s ij rs
  let A : Finset (Fin 5) := {a | outer i a ≠ outer j a}
  let B : Finset (Fin 5) := {a | outer r a ≠ outer s a}
  have ha : 3 ≤ #A := outer_distance ij
  have hb : 3 ≤ #B := outer_distance rs
  have hu : #(A ∪ B) ≤ 5 := by simpa using card_le_univ (A ∪ B)
  have hc := card_union_add_card_inter A B
  obtain ⟨a, h⟩ := card_pos.mp (show 0 < #(A ∩ B) by omega)
  obtain ⟨h1, h2⟩ := mem_inter.mp h
  obtain ⟨b, e⟩ := inner_intersects _ _ _ _ (mem_filter.mp h1).2 (mem_filter.mp h2).2
  exact ⟨(a, b), e⟩

theorem fifteen_iff (I H : Type*) [Fintype I] [Fintype H] (hn : Fintype.card H = 15) :
    ((∃ X : I → H → Bool, Four X) ↔ Fintype.card I ≤ 64) ∧
    ((∃ X : I → H → Bool, Strong X) ↔ Fintype.card I ≤ 64) := by
  have construct (hd : Fintype.card I ≤ 64) : ∃ X : I → H → Bool, Strong X := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card I ≤ Fintype.card Message by simpa [Message, Digit])
    obtain ⟨f⟩ := Fintype.card_eq.mp
      (show Fintype.card H = Fintype.card (Fin 5 × Fin 3) by simp [hn])
    refine ⟨fun i a => exampleCode (e i) (f a), ?_⟩
    intro i j r s ij rs
    obtain ⟨a, ha⟩ := example_strong (e.injective.ne ij) (e.injective.ne rs)
    exact ⟨f.symm a, by simpa⟩
  exact ⟨⟨fun ⟨_, h⟩ => h.max_rows hn.le, fun hd =>
    (construct hd).imp fun _ h => h.four⟩,
    ⟨fun ⟨_, h⟩ => h.four.max_rows hn.le, construct⟩⟩

end TensorFlatteningTests
