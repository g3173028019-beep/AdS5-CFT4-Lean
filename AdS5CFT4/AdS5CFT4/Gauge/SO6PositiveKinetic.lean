import AdS5CFT4.Gauge.SO6TraceTangent
import Mathlib.Analysis.Matrix.Order
/-! Positivity of the *actual* noncommuting scalar and vector
internal kinetic forms on the real positive-definite SL(6) scalar
slice. Uses the general matrix positive square-root theorem, not
a diagonal T or commuting perturbation. Lorentzian spacetime
contractions are distinct from this internal positive norm. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators MatrixOrder

def frobSq(X:Mat):ℝ:=∑i:Fin 6,∑j:Fin 6,(X i j)^2
theorem actual_skew_trace {X:Mat}(h:Xᵀ= -X):
    -(X*X).trace=frobSq X:=by
  unfold Matrix.trace Matrix.diag frobSq
  simp only [Matrix.mul_apply,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  have E:X j i= -X i j:=congrFun (congrFun h i) j
  rw [E];ring

theorem frob_nonnegative(X:Mat):0≤frobSq X:=by
  unfold frobSq
  exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))

theorem frob_zero {X:Mat}(h:frobSq X=0):X=0:=by
  unfold frobSq at h
  ext i j
  have H:∑j:Fin 6,(X i j)^2=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sq_nonneg _)).mp H j (Finset.mem_univ j))

theorem actual_S_factor {T:Mat}(h:T.PosDef):∃ B:Mat,Bᵀ*B=T⁻¹∧B.det≠0:=by
  have S:(T⁻¹).PosDef:=Matrix.posDef_inv_iff.mpr h
  obtain ⟨B,E⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp S.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] at E
  have N:(T⁻¹).det≠0:=S.posSemidef.posDef_iff_det_ne_zero.mp S
  refine ⟨B,E.symm,?_⟩
  intro b
  rw [E,Matrix.det_mul,b,mul_zero] at N
  exact N rfl

def dressed(B X:Mat):Mat:=B*X*Bᵀ
set_option maxHeartbeats 800000 in
theorem actual_kinetic_dressing {T B:Mat}(h:Bᵀ*B=T⁻¹)(X:Mat):
    quadratic T X=((dressed B X)*dressed B X).trace:=by
  unfold quadratic dressed
  rw [←h]
  have E:(Bᵀ*B*X*(Bᵀ*B)*X)=Bᵀ*(B*X*Bᵀ*B*X):=by noncomm_ring
  rw [E,Matrix.trace_mul_comm Bᵀ]
  congr 1
  noncomm_ring

theorem dressed_sym(B X:Mat)(h:Xᵀ=X):(dressed B X)ᵀ=dressed B X:=by
  unfold dressed
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,h,Matrix.mul_assoc]

theorem dressed_skew(B X:Mat)(h:Xᵀ= -X):(dressed B X)ᵀ= -dressed B X:=by
  unfold dressed
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,h,neg_mul,mul_neg]
  noncomm_ring

theorem dressed_zero {B X:Mat}(bn:B.det≠0)(h:dressed B X=0):X=0:=by
  unfold dressed at h
  have Bt:(Bᵀ).det≠0:=by rw [Matrix.det_transpose];exact bn
  have E:=congrArg (fun Y:Mat=>B⁻¹*Y*(Bᵀ)⁻¹) h
  rw [show B⁻¹*(B*X*Bᵀ)*(Bᵀ)⁻¹=(B⁻¹*B)*X*(Bᵀ*(Bᵀ)⁻¹) by noncomm_ring,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr bn),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr Bt),one_mul,mul_one,
    mul_zero,zero_mul] at E
  exact E

theorem actual_scalar_positive {T P:Mat}(h:T.PosDef)(hp:Pᵀ=P):
    0≤quadratic T P∧(quadratic T P=0↔P=0):=by
  obtain ⟨B,Bf,Bn⟩:=actual_S_factor h
  rw [actual_kinetic_dressing Bf,trace_square_symmetric (dressed_sym B P hp)]
  constructor
  · exact frob_nonnegative _
  · constructor
    · intro e
      exact dressed_zero Bn (frob_zero e)
    · intro z;subst P;simp [dressed]

theorem actual_vector_positive {T F:Mat}(h:T.PosDef)(hf:Fᵀ= -F):
    0≤ -quadratic T F∧(quadratic T F=0↔F=0):=by
  obtain ⟨B,Bf,Bn⟩:=actual_S_factor h
  rw [actual_kinetic_dressing Bf]
  constructor
  · rw [actual_skew_trace (dressed_skew B F hf)]
    exact frob_nonnegative _
  · constructor
    · intro e
      have E:frobSq (dressed B F)=0:=by rw [←actual_skew_trace (dressed_skew B F hf),e,neg_zero]
      exact dressed_zero Bn (frob_zero E)
    · intro z;subst F;simp [dressed]

#print axioms actual_scalar_positive
#print axioms actual_vector_positive
end AdS5CFT4.Gauge.SO6
