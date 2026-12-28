import AdS5CFT4.Perturbative.QSCKonishiPairLimit

/-! The actual charge-paired mixed Q has nonzero paired
entries since its original determinant and χ are
nondegenerate. A constant physical column normalization
therefore gives QᵀχQ=−χ and Q^i=χ^{ij}Q_j, not an assumed
left-right relation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem chi_det_ne:det physicalChi≠0:=by
  intro N
  have A:=congrArg det chi_square_exact
  rw [det_mul,N,zero_mul,det_neg,det_one] at A
  norm_num at A

theorem sympPair_det_ne(Q:Mat4)(N:det Q≠0):det (sympPair Q)≠0:=by
  unfold sympPair
  rw [det_mul,det_mul,det_transpose]
  exact mul_ne_zero (mul_ne_zero N chi_det_ne) N

theorem physicalPair_two_ne(p0:Vec4)(d:ℝ)(Q:Mat4)(N:det Q≠0)(H:sympPair Q=physicalPair p0 d):
    sympPair (kinLeading p0 d) 0 3≠0 ∧ sympPair (kinLeading p0 d) 1 2≠0:=by
  have N0:=sympPair_det_ne Q N
  rw [H] at N0
  constructor
  · intro V
    exact N0 (det_eq_zero_of_row_eq_zero (0:Fin 4) (fun j=>by fin_cases j <;>simp [physicalPair,V]))
  · intro V
    exact N0 (det_eq_zero_of_row_eq_zero (1:Fin 4) (fun j=>by fin_cases j <;>simp [physicalPair,V]))

def pairColumnScale(p0:Vec4)(d:ℝ):Vec4:=
  let L:=sympPair (kinLeading p0 d)
  ![1,1,-(L 1 2)⁻¹,(L 0 3)⁻¹]

def pairedQ(p0:Vec4)(d:ℝ)(Q:Mat4):Mat4:=Q*diagonal (pairColumnScale p0 d)

theorem pairedQ_normalized(p0:Vec4)(d:ℝ)(Q:Mat4)(N:det Q≠0)(H:sympPair Q=physicalPair p0 d):
    sympPair (pairedQ p0 d Q) = -physicalChi:=by
  obtain ⟨A,B⟩:=physicalPair_two_ne p0 d Q N H
  let F:=diagonal (pairColumnScale p0 d)
  have X:sympPair (pairedQ p0 d Q)=Fᵀ*sympPair Q*F:=by
    unfold pairedQ sympPair F
    rw [transpose_mul]
    noncomm_ring
  rw [X,H]
  ext i j
  unfold F
  rw [diagonal_transpose,mul_diagonal,diagonal_mul]
  fin_cases i <;>fin_cases j <;>simp [physicalPair,pairColumnScale,physicalChi,
    AdS5CFT4.Perturbative.QSC.chi,A,B]

theorem normalized_true_inverse(Q:Mat4)(H:sympPair Q= -physicalChi):
    Q⁻¹=physicalChi*Qᵀ*physicalChi:=by
  apply inv_eq_left_inv
  have E:physicalChi*sympPair Q=1:=by
    rw [H,mul_neg,chi_square_exact,neg_neg]
  calc
    _=physicalChi*sympPair Q:=by unfold sympPair;noncomm_ring
    _=1:=E

theorem normalized_Q_raising(Q:Mat4)(p:Vec4)(H:sympPair Q= -physicalChi):
    upQ p Q=chiAction (downQ (chiAction p) Q):=by
  rw [upQ,normalized_true_inverse Q H]
  funext a
  fin_cases a <;>
    simp [downQ,chiAction,physicalChi,AdS5CFT4.Perturbative.QSC.chi,Matrix.mul_apply,
      Matrix.mulVec,Matrix.vecMul,Matrix.transpose_apply,dotProduct,Fin.sum_univ_four] <;>ring

theorem high_actual_pair_normalized {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(R:r=(fun w=>chiAction (p w)))
    (L:∀a,p 0 a*r 0 a=kinProducts d a)(z:ℂ)(Z:High B.radius z):
    sympPair (pairedQ (p 0) d (S.highQ z))= -physicalChi:=by
  have N:∀w,r w⬝ᵥp w=0:=by rw [R];exact fun _=>chiAction_null _
  apply pairedQ_normalized _ _ _
  · rw [high_actual_determinant S B D E N z Z]
    exact kin_leading_det _ _ d D E L
  · exact high_pair_exact S B D E R z Z

#print axioms physicalPair_two_ne
#print axioms pairedQ_normalized
#print axioms normalized_Q_raising
#print axioms high_actual_pair_normalized
end AdS5CFT4.Perturbative.QSC.MixedQ
