module

public import TensorFlatteningTests.Labels

/-! Connection with simultaneous separation of two subsets. -/

@[expose] public section

namespace TensorFlatteningTests

variable {I H : Type*}

/-- A cut is nonconstant on the specified set. -/
def Splits (c : I → Bool) (A : Set I) : Prop := ∃ i ∈ A, ∃ j ∈ A, c i ≠ c j

def Simultaneous (X : I → H → Bool) : Prop :=
  ∀ A B : Set I, (∃ c, Splits c A ∧ Splits c B) →
    ∃ a, Splits (fun i => X i a) A ∧ Splits (fun i => X i a) B

theorem splits_pair (c : I → Bool) (i j : I) : Splits c {i,j} ↔ c i ≠ c j := by
  simp [Splits]
  exact Ne.symm

theorem simultaneous_iff (X : I → H → Bool) : Simultaneous X ↔ Strong X := by
  classical
  constructor
  · intro h i j r s ij rs
    have e : ∃ c, Splits c ({i,j} : Set I) ∧ Splits c ({r,s} : Set I) := by
      simp only [splits_pair]
      by_cases ri : r = i
      · exact ⟨fun a => decide (a = i), by simp [← ri, rs.symm, ri ▸ ij.symm]⟩
      by_cases si : s = i
      · exact ⟨fun a => decide (a = i), by simp [si, ri, ij.symm]⟩
      by_cases rj : r = j
      · exact ⟨fun a => decide (a = j), by simp [rj, ij, rj ▸ rs.symm]⟩
      exact ⟨fun a => decide (a = i ∨ a = r), by simp [ij.symm, Ne.symm rj, si, rs.symm]⟩
    simpa only [splits_pair] using h {i,j} {r,s} e
  rintro h A B ⟨c,⟨i,hi,j,hj,ij⟩,r,hr,s,hs,rs⟩
  obtain ⟨a,ha,hb⟩ := h (ne_of_apply_ne c ij) (ne_of_apply_ne c rs)
  exact ⟨a, ⟨i,hi,j,hj,ha⟩, r,hr,s,hs,hb⟩

end TensorFlatteningTests
