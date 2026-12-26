module

public import TensorFlatteningTests.Pivot
public import TensorFlatteningTests.Span

/-!
Existence of a two-dimensional pivot after contracting two directions
separately. Only sums of one or two coordinate evaluations are needed.
-/

@[expose] public section

namespace TensorFlatteningTests.Sufficiency

variable {J K : Type*} [Field K]

/-- The mixed coefficient of a two-by-two minor. -/
def polar (P Q : Matrix J J K) (i j k l : J) : K :=
  P i k * Q j l - P i l * Q j k + P j l * Q i k - P j k * Q i l

theorem polar_comm (P Q : Matrix J J K) (i j k l : J) :
    polar P Q i j k l = polar Q P i j k l := by
  unfold polar
  ring

/-- The mixed term is the polarization of the chosen minor. -/
theorem polar_eq (P Q : Matrix J J K) (i j k l : J) :
    polar P Q i j k l = minor (P + Q) i j k l - minor P i j k l - minor Q i j k l := by
  simp only [polar, minor, Matrix.add_apply]
  ring

/-- Linearity in the second argument. Symmetry gives the first argument. -/
theorem polar_linear (P Q R : Matrix J J K) (a b : K) (i j k l : J) :
    polar P (a • Q + b • R) i j k l =
      a * polar P Q i j k l + b * polar P R i j k l := by
  simp only [polar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem polar_self (P : Matrix J J K) (i j k l : J) :
    polar P P i j k l = 2 * minor P i j k l := by
  unfold polar minor
  ring

theorem polar_zero {P Q : Matrix J J K} (i j k l : J)
    (hp : minor P i j k l = 0) (hq : minor Q i j k l = 0)
    (hs : minor (P + Q) i j k l = 0) : polar P Q i j k l = 0 := by
  simp [polar_eq, hp, hq, hs]

/-- Expansion used to control the rows in a singular pencil. -/
theorem polar_identity (P Q : Matrix J J K) (i a k j : J) :
    P i k * (P i k * Q a j - P a k * Q i j) -
      P i j * (P i k * Q a k - P a k * Q i k) =
    P i k * polar P Q i a k j - Q i k * minor P i a k j := by
  unfold polar minor
  ring

/-- If a column of Q leaves the column line of P and the pencil
is singular, every row of Q is on the row line of P. -/
theorem row_proportional {P Q : Matrix J J K} {i a k r : J}
    (h : P i k * Q a r - P a k * Q i r ≠ 0)
    (hp : ∀ u v, minor P i a u v = 0)
    (hq : ∀ u v w z, minor Q u v w z = 0)
    (hm : ∀ u v, polar P Q i a u v = 0) (t d : J) :
    P i k * Q t d = P i d * Q t k := by
  let U (j : J) := P i k * Q a j - P a k * Q i j
  have h1 (j : J) : P i k * U j = P i j * U k := by
    unfold U
    rw [← sub_eq_zero, polar_identity, hm k j, hp k j, mul_zero, mul_zero, sub_zero]
  have h2 (j : J) : U r * Q t j = U j * Q t r := by
    unfold U
    have hQ := hq a t r j
    have hQ' := hq i t r j
    unfold minor at hQ hQ'
    linear_combination P i k * hQ - P a k * hQ'
  apply mul_left_cancel₀ (show U r ≠ 0 from h)
  linear_combination P i k * h2 d - P i d * h2 k + Q t r * h1 d

variable [Fintype J]

private theorem rank_bound_one {S T : Type*} [Fintype T]
    (M : Matrix S T K) (s : K) (hs : s ≠ 0) (u : S → K) (v : T → K)
    (h : ∀ i j, s * M i j = u i * v j) : M.rank ≤ 1 := by
  have he : s • M = Matrix.vecMulVec u v := Matrix.ext h
  rw [← Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_iff_ne_zero.mpr hs),he]
  exact Matrix.rank_vecMulVec_le _ _

/-- Under the one-axis rank bounds the pencil cannot consist exclusively
of rank-one matrices. The witnesses can be chosen as two actual slices. -/
theorem polar_witness (F : Blocks J K) (hbc : (matBC F).rank ≤ 2)
    (ha : 2 ≤ (matA F).rank) (hd : 2 ≤ (matD F).rank)
    (hs : ∀ b c i j k l, minor (F b c) i j k l = 0) :
    ∃ b c b' c' i j k l, polar (F b c) (F b' c') i j k l ≠ 0 := by
  have hne : ∃ b c i k, F b c i k ≠ 0 := by
    by_contra! he
    have h0 : matA F = 0 := Matrix.ext fun i j => he _ _ _ _
    rw [h0, Matrix.rank_zero] at ha
    omega
  obtain ⟨b,c,i,k,hp⟩ := hne
  let P := F b c
  have hcol : ∃ b' c' a r, P i k * F b' c' a r - P a k * F b' c' i r ≠ 0 := by
    by_contra! he
    have h1 := rank_bound_one (matA F) (P i k) hp (fun a => P a k)
      (fun t => F t.1 t.2.1 i t.2.2)
      (fun a t => sub_eq_zero.mp (he t.1 t.2.1 a t.2.2))
    omega
  obtain ⟨b',c',a,r,hq⟩ := hcol
  let Q := F b' c'
  have hy : ¬ ∃ x : K, ∀ t : J × J, Q t.1 t.2 = x * P t.1 t.2 := by
    rintro ⟨x,hx⟩
    apply hq
    change P i k * Q a r - P a k * Q i r = 0
    rw [show Q a r = _ from hx (a,r),show Q i r = _ from hx (i,r)]
    have h := hs b c i a k r
    change P i k * P a r - P i r * P a k = 0 at h
    dsimp only
    linear_combination x * h
  by_contra! hm
  have hg := row_proportional (P := P) (Q := Q) hq (hs b c i a)
    (hs b' c') (hm b c b' c' i a)
  have h1 := rank_bound_one (matD F) (P i k) hp (fun d => P i d)
    (fun t => F t.2.1 t.2.2 t.1 k) (by
      rintro d ⟨t,e,f⟩
      obtain ⟨x,y,h⟩ := rank_two_span (matBC F) hbc (b,c) (b',c') (i,k) hp hy (e,f)
      have h' (l : J) : F e f t l = x * P t l + y * Q t l := h (t,l)
      change P i k * F e f t d = P i d * F e f t k
      rw [h',h']
      have hh : P i k * P t d - P i d * P t k = 0 := hs b c i t k d
      linear_combination x * hh + y * hg t d)
  omega

/-- The two mixed coefficients detect the two coordinates of any slice. -/
theorem polar_separates {F : Blocks J K} (hbc : (matBC F).rank ≤ 2)
    {b c b' c' i j k l : J}
    (h : polar (F b c) (F b' c') i j k l ≠ 0)
    (hs : ∀ u v, minor (F u v) i j k l = 0)
    {u v : J} (h1 : polar (F b c) (F u v) i j k l = 0)
    (h2 : polar (F b' c') (F u v) i j k l = 0) : F u v = 0 := by
  have hn : ∃ x y, F b c x y ≠ 0 := by
    by_contra! he
    exact h (by simp [polar,he])
  obtain ⟨x,y,hx⟩ := hn
  have hy : ¬ ∃ a : K, ∀ t : J × J, F b' c' t.1 t.2 = a * F b c t.1 t.2 := by
    rintro ⟨a,ha⟩
    have hh (r s : J) : F b' c' r s = a * F b c r s := ha (r,s)
    apply h
    simp only [polar,hh]
    have hp := hs b c
    unfold minor at hp
    linear_combination 2 * a * hp
  obtain ⟨a,d,he⟩ := rank_two_span (matBC F) hbc (b,c) (b',c') (x,y) hx hy (u,v)
  have hh (r s : J) : F u v r s = a * F b c r s + d * F b' c' r s := he (r,s)
  have hp := hs b c
  have hq := hs b' c'
  unfold minor at hp hq
  simp only [polar,hh] at h1 h2
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show a * polar (F b c) (F b' c') i j k l = 0 from ?_)).resolve_right h
    unfold polar
    linear_combination h2 - 2 * d * hq
  have hd : d = 0 := by
    apply (mul_eq_zero.mp (show d * polar (F b c) (F b' c') i j k l = 0 from ?_)).resolve_right h
    unfold polar
    linear_combination h1 - 2 * a * hp
  ext r s
  simp [hh,ha,hd]

/-- No genericity or field-size hypothesis is needed. The two contractions
may each be chosen as a sum of at most two coordinate evaluations. -/
theorem pivot_exists [DecidableEq J] (F : Blocks J K) (hbc : (matBC F).rank ≤ 2)
    (ha : 2 ≤ (matA F).rank) (hd : 2 ≤ (matD F).rank) : HasPivot F := by
  unfold HasPivot
  by_contra! hn
  let e : J → J → K := fun a i => if i = a then 1 else 0
  have h0 (b c : J) : contract F (e b) (e c) = F b c := by
    ext
    simp [contract,e]
  have hL (b b' c : J) : contract F (e b + e b') (e c) = F b c + F b' c := by
    ext
    simp [contract,e,add_mul,Finset.sum_add_distrib]
  have hR (b c c' : J) : contract F (e b) (e c + e c') = F b c + F b c' := by
    ext
    simp [contract,e,add_mul,Finset.sum_add_distrib]
  have hB (b b' c c' : J) : contract F (e b + e b') (e c + e c') =
      (F b c + F b c') + (F b' c + F b' c') := by
    ext
    simp [contract,e,add_mul,Finset.sum_add_distrib]
  have hs (b c i j k l : J) : minor (F b c) i j k l = 0 := by
    rw [← h0]
    exact hn _ _ _ _ _ _
  obtain ⟨b,c,b',c',i,j,k,l,h⟩ := polar_witness F hbc ha hd hs
  have pl (x y z : J) : polar (F x z) (F y z) i j k l = 0 := by
    apply polar_zero i j k l (hs _ _ _ _ _ _) (hs _ _ _ _ _ _)
    rw [← hL]
    exact hn _ _ _ _ _ _
  have pr (x y z : J) : polar (F z x) (F z y) i j k l = 0 := by
    apply polar_zero i j k l (hs _ _ _ _ _ _) (hs _ _ _ _ _ _)
    rw [← hR]
    exact hn _ _ _ _ _ _
  have sep := fun {u v : J} => @polar_separates J K _ _ F hbc b c b' c' i j k l h
      (fun x y => hs x y i j k l) u v
  have he := sep (pr c c' b) (pl b' b c')
  have he' := sep (pl b b' c) (pr c' c b')
  apply h
  apply polar_zero i j k l (hs _ _ _ _ _ _) (hs _ _ _ _ _ _)
  have final := hn (e b + e b') (e c + e c') i j k l
  simpa only [hB,he,he',add_zero,zero_add] using final

end TensorFlatteningTests.Sufficiency
