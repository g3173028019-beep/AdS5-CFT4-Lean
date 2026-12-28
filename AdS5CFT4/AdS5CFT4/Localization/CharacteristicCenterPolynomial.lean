import AdS5CFT4.Localization.CharacteristicCenterMeasure
import AdS5CFT4.Localization.CharacteristicHeat
/-! Real SU(N) finite-rank characteristic-source polynomial from
literal tracefree Cartan insertions. Every coefficient is an original
weighted polynomial expectation, hence no differentiation of an
unproved or possibly divergent generating function. -/
open Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.CharacteristicCenter
open Polynomial MatrixStein
abbrev ProbePairs(N M:ℕ):=Fin N×Fin M
def centeredVar{N:ℕ}(i:Fin N):Poly N:=
  MvPolynomial.X i-MvPolynomial.C ((N:ℝ)⁻¹)*∑j:Fin N,MvPolynomial.X j
lemma centeredVar_read{N:ℕ}(x:cartan N)(i:Fin N):MvPolynomial.eval x (centeredVar i)=traceFree x i:=by
  simp [centeredVar,traceFree,div_eq_mul_inv,mul_comm]
def suInsertion (N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):Poly N:=
  ∏i:Fin N,∏a:Fin M,(MvPolynomial.C (z a+h)-centeredVar i)
lemma suInsertion_read (N:ℕ){M:ℕ}(z:cartan M)(h:ℝ)(x:cartan N):
    MvPolynomial.eval x (suInsertion N z h)=insert (traceFree x) z h:=by
  simp [suInsertion,insert,centeredVar_read]
lemma measured_SU_polynomial(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):W (suInsertion N z h)=fullSU N z h:=by
  unfold W avg fullSU rawSU
  simp only [map_mul,z_eval,suInsertion_read]
def subsetCoeff (N:ℕ){M:ℕ}(z:cartan M)(s:Finset (ProbePairs N M)):Poly N:=
  ∏a∈univ\s,(MvPolynomial.C (z a.2)-centeredVar a.1)
lemma actual_expansion(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):
    suInsertion N z h=
      ∑s∈(univ:Finset (ProbePairs N M)).powerset,MvPolynomial.C (h^s.card)*subsetCoeff N z s:=by
  unfold suInsertion subsetCoeff
  rw [←Fintype.prod_prod_type']
  simp_rw [show ∀a:ProbePairs N M,
    MvPolynomial.C (z a.2+h)-centeredVar a.1=
      MvPolynomial.C h+(MvPolynomial.C (z a.2)-centeredVar a.1) by intro a;rw [map_add];ring]
  rw [Finset.prod_add]
  simp only [prod_const,←map_pow]
def actualSU (N:ℕ){M:ℕ}(z:cartan M):ℝ[X]:=
  ∑s∈(univ:Finset (ProbePairs N M)).powerset,C (W (subsetCoeff N z s))*X^s.card
lemma actual_SU_eval(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):(actualSU N z).eval h=fullSU N z h:=by
  rw [←measured_SU_polynomial,actual_expansion,W_sum]
  unfold actualSU
  simp_rw [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,W_Cmul,mul_comm (h^_)]
def numerator(N:ℕ){M:ℕ}(z:cartan M):ℝ[X]:=
  (Matrix.of fun i j:Fin M↦(hermiteR (N+j.val)).comp (X+C (z i))).det
lemma numerator_eval(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):
    (numerator N z).eval h=(Characteristic.shiftedHermite N (sourceShift z h)).det:=by
  rw [numerator,←Polynomial.coe_evalRingHom,RingHom.map_det]
  congr 1
  ext i j
  simp [Characteristic.shiftedHermite,sourceShift,WilsonMultiplicative.hfun,eval_comp,add_comm]
lemma unsquared_source_shift{M:ℕ}(z:cartan M)(h:ℝ):
    (Matrix.vandermonde (sourceShift z h)).det=(Matrix.vandermonde z).det:=by
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  unfold sourceShift
  ring
lemma U_numerator(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):
    (Matrix.vandermonde z).det*fullU N z h=(numerator N z).eval h:=by
  rw [actual_U,numerator_eval,←unsquared_source_shift z h,Characteristic.measured_homogeneous]
theorem exact_SU_heat(N:ℕ)(H:0<N){M:ℕ}(z:cartan M):
    CharacteristicHeat.heat (signedScale N) (scale_ne_zero H) ((Matrix.vandermonde z).det • actualSU N z)=numerator N z:=by
  apply Polynomial.funext
  intro h
  rw [CharacteristicHeat.heat_eval_actual]
  simp only [eval_smul,smul_eq_mul,actual_SU_eval,MeasureTheory.integral_const_mul]
  rw [←normalized_center_convolution H,U_numerator]
/-- Genuine finite-rank SU arbitrary multi-determinant deconvolution.
No division by a colliding external Vandermonde is used here. -/
theorem exact_SU_homogeneous(N:ℕ)(H:0<N){M:ℕ}(z:cartan M)(h:ℝ):
    (Matrix.vandermonde z).det*fullSU N z h=
      ((CharacteristicHeat.heat (signedScale N) (scale_ne_zero H)).symm (numerator N z)).eval h:=by
  have E:=congrArg ((CharacteristicHeat.heat (signedScale N) (scale_ne_zero H)).symm) (exact_SU_heat N H z)
  rw [LinearEquiv.symm_apply_apply] at E
  rw [←E,eval_smul,smul_eq_mul,actual_SU_eval]
theorem exact_SU_distinct(N:ℕ)(H:0<N){M:ℕ}(z:cartan M)(Z:Function.Injective z)(h:ℝ):
    fullSU N z h=
      ((CharacteristicHeat.heat (signedScale N) (scale_ne_zero H)).symm (numerator N z)).eval h/(Matrix.vandermonde z).det:=by
  apply (eq_div_iff (Matrix.det_vandermonde_ne_zero_iff.mpr Z)).2
  rw [mul_comm,exact_SU_homogeneous N H]
#print axioms actual_SU_eval
#print axioms exact_SU_homogeneous
#print axioms exact_SU_distinct
end AdS5CFT4.Localization.CharacteristicCenter
