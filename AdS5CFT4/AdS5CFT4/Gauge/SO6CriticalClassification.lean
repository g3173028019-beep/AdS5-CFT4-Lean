import AdS5CFT4.Gauge.SO6CriticalOrbit
/-! Complete critical orbit classification of the positive unimodular
SL(6)/SO(6) scalar potential (g≠0). The two actual gauge orbits are the
round vacuum and the non-SUSY SO(5) stationary metric; the earlier
independently checked stability analysis applies to the latter. This is
not the larger N=8 scalar manifold or its other critical points. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators

def squashScale:ℝ:=Real.exp (-Real.log 3/6)
theorem squashScale_pos:0<squashScale:=Real.exp_pos _
theorem squashScale_norm:3*squashScale^6=1:=by
  unfold squashScale
  rw [←Real.exp_natCast_mul,show ((6:ℕ):ℝ)*(-Real.log 3/6)= -Real.log 3 by norm_num <;> ring,
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<3)]
  norm_num
theorem squashScale_unique(b:ℝ)(bp:0<b)(bn:3*b^6=1):b=squashScale:=by
  apply (pow_left_inj₀ bp.le squashScale_pos.le (by decide:6≠0)).mp
  linarith [squashScale_norm]
theorem squashVector_trace(b:ℝ):spectralSum (squashVector b)=8*b:=by
  unfold spectralSum squashVector
  rw [Fin.sum_univ_succ]
  simp
  ring
theorem shape_round:shapePolynomial (1:Mat)=(-4:ℝ)•(1:Mat):=by
  unfold shapePolynomial
  rw [mul_one,Matrix.trace_one,←sub_smul]
  norm_num
theorem shape_squash(b:ℝ):
    shapePolynomial (squashMatrix b)=(-6*b^2)•(1:Mat):=by
  have tr:(squashMatrix b).trace=8*b:=by
    unfold squashMatrix
    rw [Matrix.trace_diagonal]
    exact squashVector_trace b
  unfold shapePolynomial squashMatrix
  rw [show (diagonal (squashVector b):Mat).trace=8*b from tr,
    Matrix.diagonal_mul_diagonal,←Matrix.diagonal_smul,←Matrix.diagonal_smul]
  ext i j
  by_cases h:i=j
  · subst j
    simp only [Matrix.sub_apply,Matrix.diagonal_apply_eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
      Matrix.smul_apply,Matrix.one_apply_eq]
    by_cases e:i=0 <;> simp [squashVector,e] <;> ring
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.smul_apply,Matrix.one_apply_ne h]

theorem shape_conjugate {O:Mat}(h:orthogonalPair O)(T:Mat):
    shapePolynomial (scalarConjugate O T)=scalarConjugate O (shapePolynomial T):=by
  have tr:(O*T*Oᵀ).trace=T.trace:=by
    rw [Matrix.trace_mul_cycle,h.2,one_mul]
  have sq:(O*T*Oᵀ)*(O*T*Oᵀ)=O*(T*T)*Oᵀ:=by
    calc
      _=O*(T*(Oᵀ*O)*T)*Oᵀ:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [h.2,mul_one]
  unfold shapePolynomial scalarConjugate
  rw [tr,sq]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem conjugate_one {O:Mat}(h:orthogonalPair O)(c:ℝ):
    scalarConjugate O (c•(1:Mat))=c•(1:Mat):=by
  simp [scalarConjugate,Matrix.mul_smul,Matrix.smul_mul,h.1]
theorem squashMatrix_positive(b:ℝ)(bp:0<b):(squashMatrix b).PosDef:=by
  apply Matrix.PosDef.diagonal
  intro i
  by_cases e:i=0 <;> simp [squashVector,e,bp] <;> positivity
theorem squashMatrix_det(b:ℝ)(bn:3*b^6=1):(squashMatrix b).det=1:=by
  unfold squashMatrix squashVector
  rw [Matrix.det_diagonal,Fin.prod_univ_succ]
  simp only [ite_true,Fin.succ_ne_zero,ite_false,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  linear_combination bn

theorem actual_nonround_is_not_round {O:Mat}(h:orthogonalPair O):
    scalarConjugate O (squashMatrix squashScale)≠1:=by
  intro E
  have K:=congrArg (scalarConjugate Oᵀ) E
  rw [←conjugate_mul,h.2] at K
  have L:scalarConjugate (1:Mat) (squashMatrix squashScale)=squashMatrix squashScale:=by
    simp [scalarConjugate]
  rw [L] at K
  have R:scalarConjugate Oᵀ (1:Mat)=1:=by
    simp [scalarConjugate,h.2]
  rw [R] at K
  have a:=congrArg (fun M:Mat=>M 0 0) K
  have b:=congrArg (fun M:Mat=>M 1 1) K
  simp [squashMatrix,squashVector] at a b
  linarith

/-- Exactly two gauge-inequivalent positive determinant-one critical
orbits, with an actual determinant-one orthogonal representative.
No assumption about eigenvalue multiplicities enters this theorem. -/
theorem all_positive_SL6_critical_orbits {T:Mat}(h:T.PosDef)(dt:T.det=1):
    potentialStationary T↔T=1∨∃O:Mat,specialOrthogonal O∧
      T=scalarConjugate O (squashMatrix squashScale):=by
  constructor
  · intro stat
    rcases actual_critical_orbit h dt stat with eq|non
    · exact Or.inl eq
    · obtain ⟨b,bp,bn,O,ho,E⟩:=non
      rw [squashScale_unique b bp bn] at E
      exact Or.inr ⟨O,ho,E⟩
  · intro E
    have sym:Tᵀ=T:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.1.eq
    have hn:T.det≠0:=by rw [dt];norm_num
    apply (actual_stationary_shape hn sym).mpr
    rcases E with R|⟨O,ho,R⟩
    · rw [R];exact ⟨-4,shape_round⟩
    · rw [R];refine ⟨-6*squashScale^2,?_⟩
      rw [shape_conjugate ho.1,shape_squash,conjugate_one ho.1]
#print axioms squashScale_norm
#print axioms actual_nonround_is_not_round
#print axioms all_positive_SL6_critical_orbits
end AdS5CFT4.Gauge.SO6
