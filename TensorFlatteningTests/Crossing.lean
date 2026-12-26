module

public import TensorFlatteningTests.Join
public import TensorFlatteningTests.FourBlock

/-! From the elementary four-index implication back to full assignments. -/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] {n : I → ℕ}

def cell (c d : I → Bool) (u v : Bool) (i : I) := (c i == u) && (d i == v)

/-- A,B,C,D correspond to (true,false), (true,true), (false,true), (false,false). -/
def arrange (T : Tensor K n) (c d : I → Bool) : Blocks (Index n) K :=
  fun b k => Matrix.of fun a l => T (stitch c (stitch d b a) (stitch d k l))

private theorem compare {U V : Type*} [Fintype V]
    (T : Tensor K n) (z : Index n) (c : I → Bool)
    (M : Matrix U V K) (left : Index n → U) (right : Index n → V)
    (L : U → Index n) (R : V → Index n)
    (e : ∀ x y, M (left x) (right y) = T (stitch c x y))
    (f : ∀ x y, M x y = T (stitch c (L x) (R y))) :
    (flat T c).rank = M.rank := by
  have h : padded T c = M.submatrix left right := Matrix.ext fun x y => (e x y).symm
  have h' : M = (padded T c).submatrix L R := Matrix.ext f
  rw [← rank_padded _ _ z]
  exact le_antisymm (h ▸ M.rank_submatrix_le _ _) (h' ▸ (padded T c).rank_submatrix_le _ _)

theorem rank_AB (T : Tensor K n) (z : Index n) (c d : I → Bool) :
    (flat T c).rank = (matAB (arrange T c d)).rank := by
  apply compare T z _ _ (fun x => (x,x)) (fun y => (y,y))
    (fun ab => stitch d ab.2 ab.1) (fun kl => stitch d kl.1 kl.2)
  · intro x y
    simp [matAB,arrange]
  · exact fun _ _ => rfl

theorem rank_BC (T : Tensor K n) (z : Index n) (c d : I → Bool) :
    (flat T d).rank = (matBC (arrange T c d)).rank := by
  apply compare T z _ _ (fun x => (x,x)) (fun y => (y,y))
    (fun bk => stitch c bk.1 bk.2) (fun al => stitch c al.1 al.2)
  all_goals
    intro x y
    unfold matBC arrange
    simp only [Matrix.of_apply]
    congr 1
    funext i
    cases hi : c i <;> cases hj : d i <;> simp [stitch, hi, hj]

theorem rank_AC (T : Tensor K n) (z : Index n) (c d : I → Bool) :
    (flat T (fun i => xor (c i) (d i))).rank = (matAC (arrange T c d)).rank := by
  apply compare T z _ _ (fun x => (x,x)) (fun y => (y,y))
    (fun ak => stitch c ak.1 ak.2) (fun bl => stitch c bl.1 bl.2)
  all_goals
    intro x y
    unfold matAC arrange
    simp only [Matrix.of_apply]
    congr 1
    funext i
    cases hi : c i <;> cases hj : d i <;> simp [stitch, hi, hj]

theorem rank_A (T : Tensor K n) (z : Index n) (c d : I → Bool) :
    (flat T (cell c d true false)).rank = (matA (arrange T c d)).rank := by
  apply compare T z _ _ id (fun y => (y,y,y)) id
    (fun y => stitch c y.1 (stitch d y.2.1 y.2.2))
  all_goals
    intro x y
    unfold matA arrange
    simp only [Matrix.of_apply, id_eq]
    congr 1
    funext i
    cases hi : c i <;> cases hj : d i <;> simp [cell, stitch, hi, hj]

theorem rank_B (T : Tensor K n) (z : Index n) (c d : I → Bool) :
    (flat T (cell c d true true)).rank = (matB (arrange T c d)).rank := by
  apply compare T z _ _ id (fun y => (y,y,y)) id
    (fun y => stitch c y.1 (stitch d y.2.1 y.2.2))
  all_goals
    intro x y
    unfold matB arrange
    simp only [Matrix.of_apply, id_eq]
    congr 1
    funext i
    cases hi : c i <;> cases hj : d i <;> simp [cell, stitch, hi, hj]

theorem rank_C (T : Tensor K n) (z : Index n) (c d : I → Bool) :
    (flat T (cell c d false true)).rank = (matC (arrange T c d)).rank := by
  apply compare T z _ _ id (fun y => (y,y,y)) id
    (fun y => stitch c (stitch d y.2.1 y.1) y.2.2)
  all_goals
    intro x y
    unfold matC arrange
    simp only [Matrix.of_apply, id_eq]
    congr 1
    funext i
    cases hi : c i <;> cases hj : d i <;> simp [cell, stitch, hi, hj]

theorem rank_D (T : Tensor K n) (z : Index n) (c d : I → Bool) :
    (flat T (cell c d false false)).rank = (matD (arrange T c d)).rank := by
  apply compare T z _ _ id (fun y => (y,y,y)) id
    (fun y => stitch c (stitch d y.2.1 y.1) y.2.2)
  all_goals
    intro x y
    unfold matD arrange
    simp only [Matrix.of_apply, id_eq]
    congr 1
    funext i
    cases hi : c i <;> cases hj : d i <;> simp [cell, stitch, hi, hj]

omit [Fintype I] [DecidableEq I] in
/-- Up to reversal, every Boolean operation is constant, a projection,
a singleton cell or exclusive or. -/
theorem combine_four (G : (I → Bool) → Prop) (c d : I → Bool)
    (hk : G (fun _ => false)) (hf : ∀ b, G b → G (fun i => !(b i)))
    (hc : G c) (hd : G d) (hx : G (fun i => xor (c i) (d i)))
    (h : ∀ u v, G (cell c d u v)) (op : Bool → Bool → Bool) :
    G (fun i => op (c i) (d i)) := by
  let F (a b x y : Bool) := fun i => if c i then if d i then a else b else if d i then x else y
  have ht (a b x : Bool) : G (F a b x false) := by
    cases a <;> cases b <;> cases x
    · convert hk using 1
      funext i; simp [F]
    · convert h false true using 1
      funext i; cases hc : c i <;> cases hd : d i <;> simp [cell,F,hc,hd]
    · convert h true false using 1
      funext i; cases hc : c i <;> cases hd : d i <;> simp [cell,F,hc,hd]
    · convert hx using 1
      funext i; cases hc : c i <;> cases hd : d i <;> simp [F,hc,hd]
    · convert h true true using 1
      funext i; cases hc : c i <;> cases hd : d i <;> simp [cell,F,hc,hd]
    · convert hd using 1
      funext i; cases h1 : c i <;> cases h2 : d i <;> simp [F,h2]
    · convert hc using 1
      funext i; cases h1 : c i <;> cases h2 : d i <;> simp [F,h1,h2]
    · convert hf _ (h false false) using 1
      funext i; cases hc : c i <;> cases hd : d i <;> simp [cell,F,hc,hd]
  cases ho : op false false
  · convert ht (op true true) (op true false) (op false true) using 1
    funext i; cases h1 : c i <;> cases h2 : d i <;> simp [F,h1,h2,ho]
  convert hf _ (ht (!(op true true)) (!(op true false)) (!(op false true))) using 1
  funext i; cases h1 : c i <;> cases h2 : d i <;> simp [F,h1,h2,ho]

/-- Transfer a uniform four-index implication to all crossing cuts. -/
theorem cross_of_blocks (T : Tensor K n) (z : Index n)
    (p : ∀ F : Blocks (Index n) K, Propagates F) : CrossAt T := by
  intro c d hc hd hn op
  obtain ⟨a,b,k,l,x⟩ := p (arrange T c d)
    (by rwa [← rank_AB T z]) (by rwa [← rank_BC T z])
    (by rw [← rank_A T z]; exact hn true false)
    (by rw [← rank_B T z]; exact hn true true)
    (by rw [← rank_C T z]; exact hn false true)
    (by rw [← rank_D T z]; exact hn false false)
  apply combine_four (fun t => (flat T t).rank ≤ 2) c d
    ((rank_constant T false).trans (by decide)) _ hc hd _ _ op
  · intro t hr
    rw [rank_flip T t z]
    exact hr
  · rwa [rank_AC T z]
  intro u v
  cases u <;> cases v
  · rwa [rank_D T z]
  · rwa [rank_C T z]
  · rwa [rank_A T z]
  rwa [rank_B T z]

/-- Conditional reduction of the full detection problem to four indices. -/
theorem detects_of_blocks (h4 : 4 ≤ Fintype.card I) (z : Index n)
    (p : ∀ F : Blocks (Index n) K, Propagates F) {H : Type*}
    {X : I → H → Bool} (hw : Four X) (ht : Triple n X) : Detects K n X :=
  assemble h4 hw ht (fun T => cross_of_blocks T z p)

end TensorFlatteningTests.Sufficiency
