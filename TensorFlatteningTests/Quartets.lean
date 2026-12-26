module

public import TensorFlatteningTests.Labels

/-! Unoriented cuts and the three balanced splits on four points. -/

@[expose] public section

namespace TensorFlatteningTests
open Finset

variable {I H : Type*} (X : I → H → Bool)

/-- The listed columns realize the split ij|rs on these rows. -/
def Balanced (i j r s : I) : Prop :=
  ∃ a, X i a = X j a ∧ X r a = X s a ∧ X i a ≠ X r a

/-- At least two of the three partitions are realized. -/
def Quartets : Prop :=
  ∀ ⦃i j r s⦄, i ≠ j → r ≠ s → r ≠ i → r ≠ j → s ≠ i → s ≠ j →
    (Balanced X i j r s ∧ Balanced X i r j s) ∨
    (Balanced X i j r s ∧ Balanced X i s j r) ∨
    (Balanced X i r j s ∧ Balanced X i s j r)

theorem split_pair_iff (i j r s : I) :
    (∃ a, X i a ≠ X j a ∧ X r a ≠ X s a) ↔
    Balanced X i r j s ∨ Balanced X i s j r := by
  have he : ∀ x y z w : Bool, x ≠ y ∧ z ≠ w ↔
      (x = z ∧ y = w ∧ x ≠ y) ∨ (x = w ∧ y = z ∧ x ≠ y) := by decide
  simp_rw [he]
  exact exists_or

theorem four_iff_quartets : Four X ↔ Quartets X := by
  constructor
  · intro h i j r s ij rs ri rj si sj
    have a := (split_pair_iff X i j r s).mp (h ij rs ri rj si sj)
    have b := (split_pair_iff X i r j s).mp (h ri.symm sj.symm ij.symm rj.symm si rs.symm)
    have c := (split_pair_iff X i s j r).mp (h si.symm rj.symm ij.symm sj.symm ri rs)
    have e : Balanced X i s r j ↔ Balanced X i s j r := by
      unfold Balanced
      exact exists_congr (fun _ => by grind)
    have f : Balanced X i j s r ↔ Balanced X i j r s := by
      unfold Balanced
      exact exists_congr (fun _ => by grind)
    have g : Balanced X i r s j ↔ Balanced X i r j s := by
      unfold Balanced
      exact exists_congr (fun _ => by grind)
    tauto
  intro h i j r s ij rs ri rj si sj
  have := h ij rs ri rj si sj
  apply (split_pair_iff X i j r s).mpr
  tauto

theorem Four.crossing [Fintype I] (hw : Four X) (hd : 4 ≤ Fintype.card I) :
    ∃ a b : H, ∀ x y : Bool, ∃ i, X i a = x ∧ X i b = y := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card I by simpa)
  have cross {i j r s : I} (h : Balanced X i j r s) (g : Balanced X i r j s) :
      ∃ a b : H, ∀ x y : Bool, ∃ i, X i a = x ∧ X i b = y := by
    obtain ⟨a,ha,ha',hna⟩ := h
    obtain ⟨b,hb,hb',hnb⟩ := g
    refine ⟨a,b,?_⟩
    intro x y
    have eq : ∀ u v w : Bool, u ≠ v → u = w ∨ v = w := by decide
    rcases eq _ _ x hna with u|u <;> rcases eq _ _ y hnb with v|v
    · exact ⟨i,u,v⟩
    · exact ⟨j,ha.symm.trans u,v⟩
    · exact ⟨r,u,hb.symm.trans v⟩
    · exact ⟨s,ha'.symm.trans u,hb'.symm.trans v⟩
  have g {i j r s : I} (h : Balanced X i j r s) : Balanced X i j s r := by
    obtain ⟨a,u,v,w⟩ := h
    exact ⟨a,u,v.symm,by rwa [←v]⟩
  rcases (four_iff_quartets X).mp hw (i := e 0) (j := e 1) (r := e 2) (s := e 3)
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    with ⟨a,b⟩|⟨a,c⟩|⟨b,c⟩
  · exact cross a b
  · exact cross (g a) c
  exact cross (g b) (g c)

variable [Fintype I]

/-- The side away from a fixed root axis represents a cut up to reversal. -/
def away (r : I) (c : I → Bool) : Finset I := {i | c i ≠ c r}

theorem away_eq (r : I) (c d : I → Bool) :
    away r c = away r d ↔ c = d ∨ c = fun i => !(d i) := by
  simp only [Finset.ext_iff,away,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    by_cases hr : c r = d r
    · exact Or.inl (funext fun i => (show ∀ u v x y : Bool, (u ≠ x ↔ v ≠ y) →
        x = y → u = v by decide) _ _ _ _ (h i) hr)
    exact Or.inr (funext fun i => (show ∀ u v x y : Bool, (u ≠ x ↔ v ≠ y) →
        x ≠ y → u = !v by decide) _ _ _ _ (h i) hr)
  rintro (rfl|rfl) <;> simp

theorem away_empty (r : I) (c : I → Bool) :
    away r c = ∅ ↔ ∀ i, c i = c r := by
  simp [away,Finset.ext_iff]

variable [DecidableEq I]

theorem cut_count (r : I) :
    #((univ.image (away r)).erase ∅) = 2 ^ (Fintype.card I - 1) - 1 := by
  have he : univ.image (away r) = (univ.erase r).powerset := by
    ext s
    simp only [mem_image,mem_univ,true_and,mem_powerset]
    constructor
    · rintro ⟨c,rfl⟩ i hi
      exact mem_erase.mpr ⟨ne_of_apply_ne c (mem_filter.mp hi).2,mem_univ _⟩
    intro h
    have hr : r ∉ s := fun hs => notMem_erase _ _ (h hs)
    exact ⟨fun i => decide (i ∈ s), by ext; simp [away,hr]⟩
  rw [he,card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,
    card_erase_of_mem (mem_univ _),card_univ]

theorem cut_count_64 (r : I) (h : Fintype.card I = 64) :
    #((univ.image (away r)).erase ∅) = 9223372036854775807 := by
  rw [cut_count,h]
  decide

end TensorFlatteningTests
