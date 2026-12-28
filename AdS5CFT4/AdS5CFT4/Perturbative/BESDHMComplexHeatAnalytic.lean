import AdS5CFT4.Perturbative.BESDHMComplexHeatBound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! True holomorphic safe strip of the same continuously subtracted
DHM log-Gamma heat representation. Verify complex differentiated
integral locally with a common imaginary-part exponential majorant;
not a formal log choice or whole-sheet meromorphic continuation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MeasureTheory Set Filter
open scoped Topology

theorem complex_density_jet(a:ℂ){t:ℝ}(T:0<t):
    HasDerivAt (fun b=>complexPhaseDensity b t) (complexDerivDensity a t) a:=by
  have E:Real.exp t-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne'
  have A:HasDerivAt (fun a:ℂ=>a*(t:ℂ)) (t:ℂ) a:=by
    simpa using (hasDerivAt_id a).mul_const (t:ℂ)
  have B:=A.csin
  unfold complexPhaseDensity complexDerivDensity
  convert (A.sub B).div_const ((t*(Real.exp t-1):ℝ):ℂ) using 1
  push_cast
  field_simp [show (t:ℂ)≠0 by exact_mod_cast T.ne',
    show ((Real.exp t:ℂ)-1)≠0 by exact_mod_cast E]
  <;>ring

def complexGammaHeat(a:ℂ):ℂ:=∫t,complexPhaseDensity a t ∂timeMeasure
def complexGammaPhase(ℓ:ℝ)(a:ℂ):ℂ:=(ℓ:ℂ)*a+2*complexGammaHeat a

theorem actual_gamma_complex_derivative(a:ℂ)(A:|a.im|<1):
    HasDerivAt complexGammaHeat (∫t,complexDerivDensity a t ∂timeMeasure) a:=by
  let b:ℝ:=(|a.im|+1)/2
  let R:ℝ:=‖a‖+1
  let δ:ℝ:=min 1 (b-|a.im|)
  have B:b<1:=by unfold b;linarith
  have D:0<δ:=by unfold δ b;exact lt_min (by norm_num) (by linarith)
  have M(x:ℂ)(X:x∈Metric.ball a δ):‖x‖≤R ∧ |x.im|≤b:=by
    have K:‖x-a‖<δ:=by simpa [Metric.mem_ball,dist_eq_norm] using X
    have V:‖x‖≤‖x-a‖+‖a‖:=by
      conv_lhs => rw [←sub_add_cancel x a]
      exact norm_add_le _ _
    have I:|x.im-a.im|≤‖x-a‖:=by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (x-a)
    have J:|x.im|≤|x.im-a.im|+|a.im|:=by simpa using abs_add_le (x.im-a.im) a.im
    constructor
    · unfold R
      linarith [K.le.trans (min_le_left 1 (b-|a.im|))]
    · exact J.trans (by linarith [I,K.le.trans (min_le_right 1 (b-|a.im|))])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=timeMeasure) (F:=complexPhaseDensity) (F':=complexDerivDensity)
    (bound:=fun t=>2*R^2*stripWeight b t)
    (Metric.ball_mem_nhds a D)
    (Eventually.of_forall (fun x=>(show Measurable (complexPhaseDensity x) by
      unfold complexPhaseDensity;fun_prop).aestronglyMeasurable))
    (complex_heat_value_L1 a A)
    (complex_heat_der_L1 a A).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      intro x X
      obtain ⟨N,I⟩:=M x X
      exact (complex_heat_der_bound x b I T).trans
        (mul_le_mul_of_nonneg_right (by
          have P:‖x‖^2≤R^2:=pow_le_pow_left₀ (norm_nonneg _) N _
          linarith) (stripWeight_nonneg b T)))
    ((stripWeight_L1 b B).const_mul (2*R^2))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      exact fun x _=>complex_density_jet x T)).2

def gammaSafeStrip:Set ℂ:={a:ℂ | |a.im|<1}
theorem gammaSafeStrip_open:IsOpen gammaSafeStrip:=
  isOpen_lt (Complex.continuous_im.abs) continuous_const

theorem actual_gamma_safe_holomorphic(ℓ:ℝ):
    DifferentiableOn ℂ (complexGammaPhase ℓ) gammaSafeStrip:=by
  intro a A
  have D:=actual_gamma_complex_derivative a A
  exact (((hasDerivAt_id a).const_mul (ℓ:ℂ)).add (D.const_mul 2)).differentiableAt.differentiableWithinAt

theorem complex_phase_real(a t:ℝ):complexPhaseDensity (a:ℂ) t=(regDensity a t:ℂ):=by
  unfold complexPhaseDensity regDensity
  push_cast
  rfl

theorem actual_gamma_real_slice(ℓ a:ℝ):complexGammaPhase ℓ (a:ℂ)=(gammaPhase ℓ a:ℂ):=by
  unfold complexGammaPhase complexGammaHeat gammaPhase
  simp_rw [complex_phase_real]
  have C:(∫t,(regDensity a t:ℂ) ∂timeMeasure)=((∫t,regDensity a t ∂timeMeasure : ℝ):ℂ):=by
    exact integral_ofReal
  rw [C]
  push_cast
  rfl

#print axioms actual_gamma_complex_derivative
#print axioms actual_gamma_safe_holomorphic
#print axioms actual_gamma_real_slice
end AdS5CFT4.Perturbative.BES
