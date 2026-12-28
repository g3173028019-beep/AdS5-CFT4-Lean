import AdS5CFT4.Localization.AGTGaussianMoments
/-! Literal transport of the Liouville real-contour wave-pair
integral to a standard normalized real Gaussian. The insertion
itself may be complex; this proof preserves its complex phase
rather than replacing it with a squared real magnetic polynomial. -/
noncomputable section
open Real Complex MeasureTheory ProbabilityTheory
open scoped NNReal
namespace AdS5CFT4.Localization.AGT
def width(y:ℝ):ℝ:=Real.sqrt (MagneticCircle.v y:ℝ)
lemma var_value{y:ℝ}(Y:0<y):(MagneticCircle.v y:ℝ)=1/(8*π*y):=by
  change 1/(8*π*|y|)=_
  rw [abs_of_pos Y]
lemma width_sq{y:ℝ}(Y:0<y):width y^2=1/(8*π*y):=by
  rw [width,Real.sq_sqrt (by positivity),var_value Y]
lemma actual_gauss_map{y:ℝ}(Y:0<y):
    stdGaussian.map (fun u:ℝ↦width y*u)=gaussianReal 0 (MagneticCircle.v y):=by
  unfold stdGaussian
  rw [gaussianReal_map_const_mul]
  simp only [mul_zero,mul_one]
  congr 1
  ext
  change width y^2=(MagneticCircle.v y:ℝ)
  rw [width_sq Y,var_value Y]
lemma variance_positive{y:ℝ}(Y:0<y):0<(MagneticCircle.v y:ℝ):=by rw [var_value Y];positivity

theorem real_contour_transport{y:ℝ}(Y:0<y)(f:ℝ→ℂ)(F:Continuous f):
    (∫p:ℝ,(Real.exp (-(4*π*y)*p^2):ℂ)*f p)=
      (Real.sqrt (2*π*(MagneticCircle.v y:ℝ)):ℂ)*
        ∫u:ℝ,f (width y*u) ∂stdGaussian:=by
  have P:=variance_positive Y
  have Q:0<Real.sqrt (2*π*(MagneticCircle.v y:ℝ)):=by positivity
  have M:Measurable (fun u:ℝ↦width y*u):=by fun_prop
  rw [←integral_map (μ:=stdGaussian) M.aemeasurable F.aestronglyMeasurable,
      actual_gauss_map Y,integral_gaussianReal_eq_integral_smul (NNReal.coe_ne_zero.mp P.ne'),
      ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [gaussianPDFReal,Complex.real_smul]
  simp only [sub_zero,←Complex.ofReal_mul]
  rw [show -(p^2)/(2*(MagneticCircle.v y:ℝ))=-(4*π*y)*p^2 by
      rw [var_value Y];field_simp [pi_ne_zero,Y.ne'] <;>ring]
  push_cast
  have Z:(Real.sqrt (2*π*(MagneticCircle.v y:ℝ)):ℂ)≠0:=Complex.ofReal_ne_zero.mpr Q.ne'
  field_simp [Z]
#print axioms real_contour_transport
end AdS5CFT4.Localization.AGT
