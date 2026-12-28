import AdS5CFT4.Gauge.KKNonAbelianGeometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! Genuine six-dimensional Gaussian Lebesgue integral under
an arbitrary nonsingular real linear transformation. The
positive factor T=AᵀA is a standard matrix factorization
input, not a diagonal restriction on T. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Real Matrix MeasureTheory
open scoped BigOperators
section Generic
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def qNorm(x:ι→ℝ):ℝ:=∑i:ι,(x i)^2
def qGaussian(x:ι→ℝ):ℝ:=exp (-qNorm x)
theorem gaussian_product(x:ι→ℝ):qGaussian x=∏i:ι,exp (-(x i)^2):=by
  unfold qGaussian qNorm
  rw [←Finset.sum_neg_distrib,Real.exp_sum]
theorem actual_cartGaussian:
    (∫x:ι→ℝ,qGaussian x)=(sqrt π)^Fintype.card ι:=by
  simp_rw [gaussian_product]
  have J:(∫x:ℝ,exp (-x^2))=sqrt π:=by simpa using integral_gaussian 1
  have E:=integral_fintype_prod_volume_eq_pow (ι:=ι) (fun x:ℝ=>exp (-x^2))
  rw [J] at E
  exact E
theorem gaussian_linear_change(A:Matrix ι ι ℝ)(hA:A.det≠0)(f:(ι→ℝ)→ℝ)
    (hf:Measurable f):
    (∫x:ι→ℝ,f (A*ᵥx))=|(A.det)⁻¹| *(∫x:ι→ℝ,f x):=by
  have hM:Measurable A.mulVecLin:=A.mulVecLin.continuous_of_finiteDimensional.measurable
  change (∫x:ι→ℝ,f (A.mulVecLin x))=_
  rw [←integral_map hM.aemeasurable hf.aestronglyMeasurable,
    map_matrix_volume_pi_eq_smul_volume_pi hA,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul]
theorem actual_Gram_quadratic(A:Matrix ι ι ℝ)(x:ι→ℝ):
    qNorm (A*ᵥx)=x ⬝ᵥ (Aᵀ*A)*ᵥx:=by
  unfold qNorm
  simp only [pow_two]
  change (A*ᵥx) ⬝ᵥ (A*ᵥx)=_
  rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
end Generic

theorem actual_sixGauss(A:Mat)(hA:A.det≠0):
    (∫x:Vec,exp (-dot x (action (Aᵀ*A) x)))=π^3/|A.det|:=by
  have hf:Measurable (qGaussian (ι:=I)):=by unfold qGaussian qNorm;fun_prop
  have H:=gaussian_linear_change A hA qGaussian hf
  have S:(sqrt π)^Fintype.card I=π^3:=by
    norm_num [I]
    rw [show (sqrt π)^6=((sqrt π)^2)^3 by ring,Real.sq_sqrt pi_pos.le]
  have E:(fun x:Vec=>exp (-dot x (action (Aᵀ*A) x)))=fun x=>qGaussian (A*ᵥx):=by
    funext x
    unfold qGaussian
    rw [actual_Gram_quadratic]
    rfl
  rw [E,H,actual_cartGaussian,S,abs_inv]
  ring

theorem actual_det_factor(A:Mat):sqrt (Aᵀ*A).det=|A.det|:=by
  rw [Matrix.det_mul,Matrix.det_transpose,←pow_two,Real.sqrt_sq_eq_abs]
#print axioms actual_cartGaussian
#print axioms gaussian_linear_change
#print axioms actual_Gram_quadratic
#print axioms actual_sixGauss
#print axioms actual_det_factor
end AdS5CFT4.Gauge.KKNonAbelian
