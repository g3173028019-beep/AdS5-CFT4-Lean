import AdS5CFT4.Perturbative.GKPScalarCouplingVacuumBound

/-! Physical momentum g-response of the same scalar-hole state at
every finite real g and every fixed rapidity. Actual Hilbert-state
response enters before original thermal integration. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def holePcouplingJet(g u t:ℝ):ℝ:=quotientResponse g t*holeWeight t*(sin (u*t)/t)

theorem holePcouplingJet_L1(g u:ℝ):IntegrableOn (holePcouplingJet g u) (Ioi 0):=by
  apply (holeWeight_linear_L1.const_mul (scalarSlopeCap g*|u|)).mono'
  · unfold holePcouplingJet
    exact (((quotientResponse_meas g).mul (show Measurable holeWeight by unfold holeWeight;fun_prop)).mul
      (by fun_prop:Measurable (fun t:ℝ=>sin (u*t)/t))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold holePcouplingJet
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (quotient_response_linear_bound g t) (holeWeight_nonneg T))
      (sin_rapidity_bound u T) (abs_nonneg _) (by positivity [scalarSlopeCap_nonneg g,holeWeight_nonneg T])).trans_eq (by ring)

theorem actual_holeP_integral_g_jet(g u:ℝ):
    HasDerivAt (fun a=>∫t in Ioi (0:ℝ),holePcorrection a u t)
      (∫t in Ioi (0:ℝ),holePcouplingJet g u t) g:=by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  let F:ℝ→ℝ→ℝ:=fun h t=>h⁻¹*(holePcorrection (g+h) u t-holePcorrection g u t)
  have M(h:ℝ):Measurable (F h):=by
    unfold F holePcorrection
    have W:Measurable holeWeight:=by unfold holeWeight;fun_prop
    have T(a:ℝ):Measurable (fun t:ℝ=>physicalQuotient a t*holeWeight t*(sin (u*t)/t)):=
      (((physicalQuotient a).continuous.measurable.mul W).mul (by fun_prop))
    exact measurable_const.mul ((T (g+h)).sub (T g))
  have D:Tendsto (fun h=>∫t in Ioi (0:ℝ),F h t) (𝓝[≠] 0)
      (𝓝 (∫t in Ioi (0:ℝ),holePcouplingJet g u t)):=by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>(scalarSlopeCap g*|u|)*((1+|t|)*holeWeight t))
    · exact Eventually.of_forall (fun h=>(M h).aestronglyMeasurable)
    · filter_upwards [actual_quotient_slope_uniform g] with h B
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      have E:F h t=(h⁻¹*(physicalQuotient (g+h) t-physicalQuotient g t))*holeWeight t*(sin (u*t)/t):=by
        unfold F holePcorrection
        ring
      rw [E,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (B t) (holeWeight_nonneg T)) (sin_rapidity_bound u T)
        (abs_nonneg _) (by positivity [scalarSlopeCap_nonneg g,holeWeight_nonneg T])).trans_eq (by ring)
    · exact holeWeight_linear_L1.const_mul _
    · apply ae_of_all
      intro t
      have J:=(((actual_quotient_g_jet g t).tendsto_slope_zero.mul_const (holeWeight t)).mul_const (sin (u*t)/t))
      apply J.congr
      intro h
      unfold F holePcorrection
      change ((h⁻¹*(physicalQuotient (g+h) t-physicalQuotient g t))*holeWeight t)*(sin (u*t)/t)=_
      ring
  apply D.congr
  intro h
  unfold F
  rw [integral_const_mul,integral_sub (holeP_L1 (g+h) u) (holeP_L1 g u)]
  rfl

theorem actual_hole_momentum_g_jet(g u:ℝ):
    HasDerivAt (fun a=>holeMomentum a u)
      (-16*g*(∫t in Ioi (0:ℝ),holePcorrection g u t)-
        8*g^2*(∫t in Ioi (0:ℝ),holePcouplingJet g u t)) g:=by
  have J:HasDerivAt (fun a:ℝ=>8*a^2) (16*g) g:=by
    convert ((hasDerivAt_id' g).pow 2).const_mul 8 using 1 <;> ring
  have T:=(J.mul (actual_holeP_integral_g_jet g u)).const_sub (2*u)
  unfold holeMomentum
  convert T using 1 <;>ring

#print axioms actual_hole_momentum_g_jet
end AdS5CFT4.Perturbative.BES.Cusp
