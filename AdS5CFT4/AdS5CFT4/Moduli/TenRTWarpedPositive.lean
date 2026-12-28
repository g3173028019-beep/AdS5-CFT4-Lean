import AdS5CFT4.Moduli.TenRTWarpedRank
/-! True positivity of the physical tangent restriction of T⁻¹
for an arbitrary positive scalar matrix. Work in abstract frame
dimension to avoid concrete large inverse matrix expansions. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT.Warped
open Matrix Finset Real
open scoped Matrix BigOperators

theorem pair_dot {n:ℕ}(T:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)(u v:Fin (n+1)→ℝ):
    pair T u v=dotProduct u (T.mulVec v):=by
  unfold pair dotProduct Matrix.mulVec
  apply sum_congr rfl
  intro i _
  simp only [dotProduct]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem positive_inverse_strict {ι:Type*}[Fintype ι][DecidableEq ι](T:Matrix ι ι ℝ)
    (hT:IsUnit T.det)(positive:∀v:ι→ℝ,v≠0→0<dotProduct v (T.mulVec v))
    (q:ι→ℝ)(qn:q≠0):0<dotProduct q (T⁻¹.mulVec q):=by
  let w:=T⁻¹.mulVec q
  have Eq:T.mulVec w=q:=by unfold w;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hT,Matrix.one_mulVec]
  have wn:w≠0:=by
    intro z
    rw [z,Matrix.mulVec_zero] at Eq
    exact qn Eq.symm
  change 0<dotProduct q w
  rw [←Eq,dotProduct_comm]
  exact positive w wn

theorem extended_minor_quadratic {n:ℕ}(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)(v:Fin n→ℝ):
    dotProduct v ((fiber T O).mulVec v)=
      dotProduct (Fin.cons 0 v) ((Oᵀ*T⁻¹*O).mulVec (Fin.cons 0 v)):=by
  unfold fiber dotProduct Matrix.mulVec
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add]
  apply sum_congr rfl
  intro i _
  simp only [dotProduct]
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero,Fin.cons_succ,submatrix]

theorem fiber_positive {n:ℕ}(T O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hT:T.det=1)(hO:Oᵀ*O=1)
    (positive:∀v:Fin (n+1)→ℝ,v≠0→0<pair T v v)
    (v:Fin n→ℝ)(vn:v≠0):
    0<dotProduct v ((fiber T O).mulVec v):=by
  let u:Fin (n+1)→ℝ:=Fin.cons 0 v
  let w:=O.mulVec u
  have eq:Oᵀ.mulVec w=u:=by unfold w;rw [Matrix.mulVec_mulVec,hO,Matrix.one_mulVec]
  have wn:w≠0:=by
    intro z
    rw [z,Matrix.mulVec_zero] at eq
    apply vn
    funext i
    have h:=congrFun eq i.succ
    exact h.symm
  rw [extended_minor_quadratic]
  change 0<dotProduct u ((Oᵀ*T⁻¹*O).mulVec u)
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
  change 0<dotProduct w (T⁻¹.mulVec w)
  apply positive_inverse_strict T (isUnit_iff_ne_zero.mpr (by rw [hT];norm_num)) _ w wn
  intro a an
  rw [←pair_dot]
  exact positive a an

#print axioms positive_inverse_strict
#print axioms extended_minor_quadratic
#print axioms fiber_positive
end AdS5CFT4.Moduli.TenRT.Warped
