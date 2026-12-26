module

public import TensorFlatteningTests.FourBlock

/-! A full-rank two-by-two submatrix for a bilinear evaluation. -/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency
variable {J K : Type*} [Field K]

def minor (P : Matrix J J K) (i j k l : J) : K :=
  P i k * P j l - P i l * P j k

variable [Fintype J]

def contract (F : Blocks J K) (s t : J → K) : Matrix J J K :=
  Matrix.of fun a d => ∑ b, s b * ∑ c, t c * F b c a d

def HasPivot (F : Blocks J K) : Prop :=
  ∃ (s t : J → K) (i j k l : J), minor (contract F s t) i j k l ≠ 0

end TensorFlatteningTests.Sufficiency
