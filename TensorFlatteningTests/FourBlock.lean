module

public import TensorFlatteningTests.Cuts
public import TensorFlatteningTests.Separation

/-! The four-block problem uses full assignments for all four indices. -/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency

variable {J K : Type*} [Fintype J] [Field K]

abbrev Blocks (J K : Type*) := J → J → Matrix J J K

def matAB (F : Blocks J K) : Matrix (J × J) (J × J) K :=
  Matrix.of fun ab cd => F ab.2 cd.1 ab.1 cd.2

def matBC (F : Blocks J K) : Matrix (J × J) (J × J) K :=
  Matrix.of fun bc ad => F bc.1 bc.2 ad.1 ad.2

def matAC (F : Blocks J K) : Matrix (J × J) (J × J) K :=
  Matrix.of fun ac bd => F bd.1 ac.2 ac.1 bd.2

def matA (F : Blocks J K) : Matrix J (J × J × J) K :=
  Matrix.of fun a bcd => F bcd.1 bcd.2.1 a bcd.2.2

def matB (F : Blocks J K) : Matrix J (J × J × J) K :=
  Matrix.of fun b acd => F b acd.2.1 acd.1 acd.2.2

def matC (F : Blocks J K) : Matrix J (J × J × J) K :=
  Matrix.of fun c abd => F abd.2.1 c abd.1 abd.2.2

def matD (F : Blocks J K) : Matrix J (J × J × J) K :=
  Matrix.of fun d abc => F abc.2.1 abc.2.2 abc.1 d

/-- Precisely the implication required from four-index matrix algebra. -/
def Propagates (F : Blocks J K) : Prop :=
  (matAB F).rank ≤ 2 → (matBC F).rank ≤ 2 →
  2 ≤ (matA F).rank → 2 ≤ (matB F).rank → 2 ≤ (matC F).rank → 2 ≤ (matD F).rank →
  (matA F).rank ≤ 2 ∧ (matB F).rank ≤ 2 ∧
    (matC F).rank ≤ 2 ∧ (matD F).rank ≤ 2 ∧ (matAC F).rank ≤ 2

end TensorFlatteningTests.Sufficiency
