import AdS5CFT4.SUSY.ComplexSpinEndpointMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Exponential factor of the true integrated Gauss terms. Differentiating
under the actual restricted endpoint measure is justified by L¹ mass
times bounded -log(1-r) on 0<r<c<1; no exchange with an unsmeared
Lorentzian distribution is made. -/
noncomputable section
namespace AdS5CFT4.SUSY.ComplexSpin
open Real Complex Set Filter MeasureTheory MarginalSpin PositiveLightcone CrossedDO
open scoped Topology Classical

def refExp(w:ℝ→ℝ)(n:ℕ)(h:ℂ)(r:ℝ):ℂ:=
  (refPower w n r:ℂ)*Complex.exp ((Real.log (1-r):ℂ)*h)

def refExpDerivative(w:ℝ→ℝ)(n:ℕ)(h:ℂ)(r:ℝ):ℂ:=
  (refPower w n r:ℂ)*((Real.log (1-r):ℂ)*Complex.exp ((Real.log (1-r):ℂ)*h))

def refExpIntegral(c:ℝ)(w:ℝ→ℝ)(n:ℕ)(h:ℂ):ℂ:=∫r,refExp w n h r ∂endpointMeasure c

lemma actual_refExp_measurable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ)(h:ℂ):
    Measurable (refExp w n h):=by
  unfold refExp refPower
  have E:=Q.measurable
  fun_prop

lemma actual_refExpDerivative_measurable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ)(h:ℂ):
    Measurable (refExpDerivative w n h):=by
  unfold refExpDerivative refPower
  have E:=Q.measurable
  fun_prop

lemma actual_exp_bound(h:ℂ)(H:0<h.re)(z:ℝ)(Z:z∈UnitOpen):
    ‖Complex.exp ((Real.log z:ℂ)*h)‖≤1:=by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos Z.1.le Z.2.le) H.le)

lemma actual_refExp_norm_bound{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ)(h:ℂ)(H:0<h.re):
    ∀ᵐ r ∂endpointMeasure c,‖refExp w n h r‖≤refPower w n r:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P
  have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
  have A:0≤refPower w n r:=mul_nonneg P (pow_nonneg Z.1.le _)
  unfold refExp
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg A]
  exact mul_le_of_le_one_right A (actual_exp_bound h H (1-r) Z)

lemma actual_refExp_integrable{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ)(h:ℂ)(H:0<h.re):
    Integrable (refExp w n h) (endpointMeasure c):=
  (actual_reference_power_integrable Q n).mono' (actual_refExp_measurable Q n h).aestronglyMeasurable
    (actual_refExp_norm_bound Q n h H)

theorem actual_refExp_integral_derivative{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ)(h:ℂ)(H:0<h.re):
    HasDerivAt (refExpIntegral c w n) (∫r,refExpDerivative w n h r ∂endpointMeasure c) h:=by
  unfold refExpIntegral
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=complexHalfPlane) (F':=refExpDerivative w n)
    (bound:=fun r=>(-Real.log (1-c))*refPower w n r)
    (actual_halfPlane_open.mem_nhds H) ?_ (actual_refExp_integrable Q n h H)
      (actual_refExpDerivative_measurable Q n h).aestronglyMeasurable ?_ ?_ ?_).2
  · exact .of_forall (fun v=>(actual_refExp_measurable Q n v).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P v V
    have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
    have A:0≤refPower w n r:=mul_nonneg P (pow_nonneg Z.1.le _)
    have L0:Real.log (1-r)≤0:=Real.log_nonpos Z.1.le Z.2.le
    have L:-Real.log (1-r)≤ -Real.log (1-c):=
      neg_le_neg (Real.log_le_log (sub_pos.mpr Q.range.2) (by linarith [hr.2]))
    unfold refExpDerivative
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg A,
      Real.norm_eq_abs,abs_of_nonpos L0]
    calc
      _≤refPower w n r*((-Real.log (1-r))*1):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (actual_exp_bound v V _ Z) (by linarith)) A
      _≤_:=by rw [mul_one,mul_comm (-Real.log (1-c))];exact mul_le_mul_of_nonneg_left L A
  · exact (actual_reference_power_integrable Q n).const_mul _
  · exact .of_forall (fun r v _=>by
      unfold refExp refExpDerivative
      have E:HasDerivAt (fun v:ℂ=>Complex.exp ((Real.log (1-r):ℂ)*v))
        ((Real.log (1-r):ℂ)*Complex.exp ((Real.log (1-r):ℂ)*v)) v:=by
        convert (Complex.hasDerivAt_exp _).comp v ((hasDerivAt_id v).const_mul ((Real.log (1-r):ℝ):ℂ)) using 1 <;> simp [Function.comp_def] <;> ring
      exact E.const_mul _)

theorem actual_refExp_integral_holomorphic{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w)(n:ℕ):
    DifferentiableOn ℂ (refExpIntegral c w n) complexHalfPlane:=
  fun h H=>(actual_refExp_integral_derivative Q n h H).differentiableAt.differentiableWithinAt

#print axioms actual_refExp_integral_derivative
end AdS5CFT4.SUSY.ComplexSpin
