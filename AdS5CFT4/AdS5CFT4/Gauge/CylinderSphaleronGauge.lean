import AdS5CFT4.Gauge.CylinderSphaleronMatrix
/-! Exact flat vacuum in the physical SU(2) map q↦qMat(q).
The matrix basis is the actual right Maurer–Cartan derivative,
not merely a set of abstract Pauli symbols. Original covariant
divergence uses the previously measured PWMM spatial connection. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron
open Matrix Complex Quaternion
open AdS5CFT4.Localization.LensHolonomy
open scoped Matrix Quaternion
def qMatLin : ℍ[ℝ] →ₗ[ℝ] M where
  toFun:=qMat
  map_add' q p:=by
    ext a b
    fin_cases a <;>fin_cases b <;>apply Complex.ext <;>simp [qMat] <;>ring
  map_smul' c q:=by
    ext a b
    fin_cases a <;>fin_cases b <;>apply Complex.ext <;>simp [qMat,Quaternion.re_smul,Quaternion.imI_smul,
      Quaternion.imJ_smul,Quaternion.imK_smul]
theorem true_qMat_derivative (q v:ℍ[ℝ]):
    fderiv ℝ qMat q v=qMat v:=by
  change fderiv ℝ qMatLin q v=_
  have H:fderiv ℝ qMatLin q=qMatLin.toContinuousLinearMap:=qMatLin.toContinuousLinearMap.hasFDerivAt.fderiv
  exact congrArg (fun m : ℍ[ℝ] →L[ℝ] M=>m v) H
def rightFrame(R:ℝ)(i:Fin 3)(q:ℍ[ℝ]):ℍ[ℝ]:=R⁻¹ • (axisQ i*q)
theorem actual_puregauge(R:ℝ)(hr:R≠0)(f:ℝ)(i:Fin 3)(q:ℍ[ℝ])(hq:Quaternion.normSq q=1):
    X R f i=((-Complex.I)*f) • (fderiv ℝ qMat q (rightFrame R i q)*(qMat q)ᴴ):=by
  rw [true_qMat_derivative,show qMat (rightFrame R i q)=R⁻¹ • qMat (axisQ i*q) by exact qMatLin.map_smul' _ _]
  rw [qMat_mul,smul_mul_assoc,Matrix.mul_assoc,←qMat_star,←qMat_mul,Quaternion.self_mul_star,hq]
  simp [qMat_one,X,J,smul_smul]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  push_cast
  simp only [smul_smul]
  module
def grad(A B:M):M:=(-Complex.I) • (A*B-B*A)
def gauss(R f v:ℝ):M:=∑i:Fin 3,grad (X R f i) (E R v i)
theorem actual_gauss(R f v:ℝ):gauss R f v=0:=by
  unfold gauss grad E X
  simp_rw [smul_mul_smul]
  simp [mul_comm]
def physicalDiv(R f v a:ℝ)(j:Fin 3):M:=
   -E R a j+(∑i:Fin 3,grad (X R f i) (spatialF R f i j))+((-2/R:ℝ):ℂ) • B R f j
theorem actual_Euler(R f v a:ℝ)(hr:R≠0)(j:Fin 3):
    physicalDiv R f v a j=(((a/R+4*f*(f-1)*(2*f-1)/R^3:ℝ)):ℂ) • J j:=by
  unfold physicalDiv grad E
  simp_rw [actual_curvature R f hr,magnetic_read R f hr]
  unfold X
  simp_rw [Finset.mul_sum,Finset.sum_mul,smul_mul_smul,generator_product]
  have Z:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr
  fin_cases j <;>simp [Fin.sum_univ_three,eps,smul_smul,smul_sub,smul_add,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow] <;>
    push_cast <;>field_simp [Z] <;>match_scalars <;>ring_nf <;>simp [Complex.I_sq] <;>field_simp [Z] <;>ring
theorem static_sphaleron_actual(R:ℝ)(hr:R≠0):
    gauss R (1/2) 0=0∧∀j,physicalDiv R (1/2) 0 0 j=0:=by
  constructor
  · exact actual_gauss _ _ _
  · intro j;rw [actual_Euler R _ _ _ hr];norm_num
#print axioms actual_puregauge
#print axioms actual_gauss
#print axioms actual_Euler
#print axioms static_sphaleron_actual
end AdS5CFT4.Gauge.CylinderSphaleron
