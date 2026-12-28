import AdS5CFT4.Perturbative.BESBoseMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! The actual derivative of the continuously subtracted DHM
log-Gamma heat representation. The known physical-sheet logΓ
representation is explicit source input; its derivative here is
a true dominated parameter integral. The finite-g curvature kernel
has rigorous uniform weak-coupling remainder from Bose moments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Real Set Filter MeasureTheory BES
open scoped Topology

abbrev heatMeasure:Measure ℝ:=volume.restrict (Ioi 0)
def phaseDensity(a t:ℝ):ℝ:=(a*t-sin (a*t))/(t*(exp t-1))
def derivDensity(a t:ℝ):ℝ:=(1-cos (a*t))/(exp t-1)
def regGamma(a:ℝ):ℝ:=∫ t,derivDensity a t ∂heatMeasure

theorem density_bounds(a:ℝ){t:ℝ}(T:0<t):
    0≤derivDensity a t ∧ derivDensity a t≤a^2/2*boseMoment 2 t:=by
  have E:0<exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  constructor
  · exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) E.le
  · unfold derivDensity boseMoment
    calc
      _≤(a*t)^2/2/(exp t-1):=div_le_div_of_nonneg_right
        (by linarith [one_sub_sq_div_two_le_cos (x:=a*t)]) E.le
      _=_:=by ring

theorem phase_L1(a:ℝ):Integrable (phaseDensity a) heatMeasure:=by
  apply ((bose_L1 2 (by decide)).const_mul (|a|^3/6)).mono'
  · exact (show Measurable (phaseDensity a) by unfold phaseDensity;fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    have E:0<exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
    unfold phaseDensity boseMoment
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos T E)]
    calc
      _≤(|a*t|^3/6)/(t*(exp t-1)):=div_le_div_of_nonneg_right (abs_sub_sin_le _) (mul_pos T E).le
      _=_:=by rw [abs_mul,abs_of_pos (show 0<t from T)];field_simp [(show 0<t from T).ne',E.ne'] <;>ring

theorem deriv_L1(a:ℝ):Integrable (derivDensity a) heatMeasure:=by
  apply ((bose_L1 2 (by decide)).const_mul (a^2/2)).mono'
  · exact (show Measurable (derivDensity a) by unfold derivDensity;fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_eq_abs,abs_of_nonneg (density_bounds a T).1]
    exact (density_bounds a T).2

theorem actual_density_derivative(a:ℝ){t:ℝ}(T:0<t):
    HasDerivAt (fun a=>phaseDensity a t) (derivDensity a t) a:=by
  have E:0<exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  have A:HasDerivAt (fun a=>a*t) t a:=by simpa using (hasDerivAt_id a).mul_const t
  have H:HasDerivAt (fun a=>sin (a*t)) (cos (a*t)*t) a:=A.sin
  unfold phaseDensity derivDensity
  convert (A.sub H).div_const (t*(exp t-1)) using 1
  field_simp [T.ne',E.ne']
  <;> ring

theorem actual_gamma_heat_derivative(a:ℝ):
    HasDerivAt (fun a=>∫ t,phaseDensity a t ∂heatMeasure) (regGamma a) a:=by
  unfold regGamma
  let R:=|a|+1
  have R0:0<R:=by unfold R;positivity
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=heatMeasure) (F:=phaseDensity) (F':=derivDensity) (bound:=fun t=>R^2/2*boseMoment 2 t)
    (Metric.ball_mem_nhds a (by norm_num:0<(1:ℝ)))
    (Eventually.of_forall (fun x=>(show Measurable (phaseDensity x) by unfold phaseDensity;fun_prop).aestronglyMeasurable))
    (phase_L1 a)
    (show AEStronglyMeasurable (derivDensity a) heatMeasure from (deriv_L1 a).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      intro x X
      have H:|x|≤R:=by
        unfold R
        have K:|x-a|<1:=by simpa [Metric.mem_ball,Real.dist_eq] using X
        have E:|x|≤|x-a|+|a|:=by simpa using abs_add_le (x-a) a
        linarith
      rw [Real.norm_eq_abs,abs_of_nonneg (density_bounds x T).1]
      apply (density_bounds x T).2.trans
      apply mul_le_mul_of_nonneg_right _ (bose_nonneg 2 T)
      have D:x^2≤R^2:=by rw [←sq_abs];nlinarith [abs_nonneg x]
      linarith)
    ((bose_L1 2 (by decide)).const_mul (R^2/2))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      exact fun x _=>actual_density_derivative x T)).2

theorem gamma_continuous:Continuous regGamma:=by
  -- derivative of the heat kernel is separately continuous by dominated convergence
  apply continuous_iff_continuousAt.mpr
  intro a
  let R:=|a|+1
  have H:∀ᶠ x:ℝ in 𝓝 a, |x|≤R:=by
    have E:ContinuousAt (fun x:ℝ=>|x|) a:=continuous_abs.continuousAt
    exact E.tendsto.eventually (Iic_mem_nhds (by unfold R;linarith))
  unfold regGamma
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound:=fun t=>R^2/2*boseMoment 2 t)
  · exact Eventually.of_forall (fun x=>(deriv_L1 x).aestronglyMeasurable)
  · filter_upwards [H] with x X
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_eq_abs,abs_of_nonneg (density_bounds x T).1]
    apply (density_bounds x T).2.trans
    apply mul_le_mul_of_nonneg_right _ (bose_nonneg 2 T)
    have D:x^2≤R^2:=by rw [←sq_abs];nlinarith [abs_nonneg x]
    linarith
  · exact (bose_L1 2 (by decide)).const_mul _
  · apply ae_of_all
    intro t
    exact (show Continuous (fun x=>derivDensity x t) by unfold derivDensity;fun_prop).continuousAt.tendsto

theorem gamma_uniform_remainder(a:ℝ):
    0≤a^2*zeta 3-regGamma a ∧ a^2*zeta 3-regGamma a≤a^4*zeta 5:=by
  let f:ℝ→ℝ:=fun t=>a^2/2*boseMoment 2 t-derivDensity a t
  have A:Integrable f heatMeasure:=((bose_L1 2 (by decide)).const_mul _).sub (deriv_L1 a)
  have B:∀ᵐ t ∂heatMeasure,0≤f t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact sub_nonneg.mpr (density_bounds a T).2
  have C:∀ᵐ t ∂heatMeasure,f t≤a^4/24*boseMoment 4 t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    have E:0<exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
    unfold f derivDensity boseMoment
    have H:((a*t)^2/2-(1-cos (a*t)))≤(a*t)^4/24:=by
      linarith [cos_le_one_sub_sq_div_two_add_pow_four (a*t)]
    convert div_le_div_of_nonneg_right H E.le using 1 <;> ring
  have D:Integrable (fun t=>a^4/24*boseMoment 4 t) heatMeasure:=(bose_L1 4 (by decide)).const_mul _
  have H:=integral_nonneg_of_ae B
  have J:=integral_mono_ae A D C
  have G:(∫t,f t ∂heatMeasure)=a^2*zeta 3-regGamma a:=by
    unfold f regGamma
    rw [integral_sub ((bose_L1 2 (by decide)).const_mul _) (deriv_L1 a),integral_const_mul,bose_eval 2 (by decide)]
    norm_num <;> ring
  have K:(∫t,a^4/24*boseMoment 4 t ∂heatMeasure)=a^4*zeta 5:=by
    rw [integral_const_mul,bose_eval 4 (by decide)]
    norm_num <;> ring
  rw [G] at H J
  rw [K] at J
  exact ⟨H,J⟩

#print axioms actual_gamma_heat_derivative
#print axioms gamma_continuous
#print axioms gamma_uniform_remainder
end AdS5CFT4.Perturbative.QSC.Curvature
