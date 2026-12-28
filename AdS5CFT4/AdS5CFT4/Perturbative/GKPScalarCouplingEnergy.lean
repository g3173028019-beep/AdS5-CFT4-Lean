import AdS5CFT4.Perturbative.GKPScalarCouplingEnergyFactor

/-! Genuine coupling derivative of the absolute scalar-hole energy
at every finite real g, fixed real rapidity. Use actual previous
absolute source and the independently verified Hilbert response.
The Bessel subtraction contributes its own distinct derivative;
it cannot be dropped when differentiating relative dispersion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def holeEcouplingJet(g u t:ℝ):ℝ:=
  quotientResponse g (-t)*holeWeight t*energyFactor g u t+
  physicalQuotient g (-t)*holeWeight t*energyFactorJet g t

theorem holeEcouplingJet_meas(g u:ℝ):Measurable (holeEcouplingJet g u):=by
  unfold holeEcouplingJet
  have W:Measurable holeWeight:=by unfold holeWeight;fun_prop
  exact ((((quotientResponse_meas g).comp measurable_neg).mul W).mul (energyFactor_meas g u)).add
    ((((physicalQuotient g).continuous.measurable.comp measurable_neg).mul W).mul (energyFactorJet_meas g))

def absoluteCouplingCap(g u:ℝ):ℝ:=
  scalarSlopeCap g*(2*(|g|+1)+1/2+|u|)+2*‖physicalQuotient g‖

theorem absoluteCouplingCap_nonneg(g u:ℝ):0≤absoluteCouplingCap g u:=by
  unfold absoluteCouplingCap
  positivity [scalarSlopeCap_nonneg g]

theorem actual_absolute_mode_jet(g u:ℝ){t:ℝ}(T:0<t):
    HasDerivAt (fun a=>holeAbsoluteMode a u t) (holeEcouplingJet g u t) g:=by
  have J:=(((actual_quotient_g_jet g (-t)).mul_const (holeWeight t)).mul
    (actual_energyFactor_jet g u T))
  unfold holeAbsoluteMode holeEcouplingJet energyFactor at *
  convert J using 1 <;>ring

theorem energyFactor_bound{g u t:ℝ}(T:0<t):|energyFactor g u t|≤2*|g|+1/2+|u|:=
  absolute_energy_mode_bound g u T

theorem actual_absolute_mode_slope_uniform(g u:ℝ):
    ∀ᶠ h:ℝ in 𝓝[≠] 0, ∀t:ℝ,0<t→
      |h⁻¹*(holeAbsoluteMode (g+h) u t-holeAbsoluteMode g u t)|≤absoluteCouplingCap g u*((1+|t|)*holeWeight t):=by
  have Q:∀ᶠ h:ℝ in 𝓝[≠] 0,|h|≤1:=
    (((continuous_abs.tendsto 0).eventually_lt_const (by norm_num)).filter_mono nhdsWithin_le_nhds).mono (fun _ T=>T.le)
  filter_upwards [self_mem_nhdsWithin,Q,actual_quotient_slope_uniform g] with h H0 H1 B t T
  change h≠0 at H0
  have G:|g+h|≤|g|+1:=(abs_add_le _ _).trans (by linarith)
  have K:=energyFactor_bound (g:=g+h) (u:=u) T
  have P:=energyFactor_slope_bound g h u T H0
  have V:=B (-t)
  rw [abs_neg] at V
  have E:|physicalQuotient g (-t)|≤‖physicalQuotient g‖:=by
    simpa [Real.norm_eq_abs] using (physicalQuotient g).norm_coe_le_norm (-t)
  have I:h⁻¹*(holeAbsoluteMode (g+h) u t-holeAbsoluteMode g u t)=
      (h⁻¹*(physicalQuotient (g+h) (-t)-physicalQuotient g (-t)))*holeWeight t*energyFactor (g+h) u t+
      physicalQuotient g (-t)*holeWeight t*(h⁻¹*(energyFactor (g+h) u t-energyFactor g u t)):=by
    unfold holeAbsoluteMode energyFactor
    ring
  rw [I]
  have A:|h⁻¹*(physicalQuotient (g+h) (-t)-physicalQuotient g (-t))*holeWeight t*energyFactor (g+h) u t|≤
      scalarSlopeCap g*(1+|t|)*holeWeight t*(2*(|g|+1)+1/2+|u|):=by
    rw [abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right V (holeWeight_nonneg T)) (K.trans (by linarith))
      (abs_nonneg _) (by positivity [scalarSlopeCap_nonneg g,holeWeight_nonneg T])
  have D:|physicalQuotient g (-t)*holeWeight t*(h⁻¹*(energyFactor (g+h) u t-energyFactor g u t))|≤
      ‖physicalQuotient g‖*holeWeight t*2:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right E (holeWeight_nonneg T)) P (abs_nonneg _) (by positivity [holeWeight_nonneg T])
  apply (abs_add_le _ _).trans ((add_le_add A D).trans ?_)
  unfold absoluteCouplingCap
  have Z:0≤‖physicalQuotient g‖*holeWeight t*|t|:=by positivity [holeWeight_nonneg T]
  nlinarith only [Z]

theorem actual_absolute_energy_integral_g_jet(g u:ℝ):
    HasDerivAt (fun a=>∫t in Ioi (0:ℝ),holeAbsoluteMode a u t)
      (∫t in Ioi (0:ℝ),holeEcouplingJet g u t) g:=by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  let F:ℝ→ℝ→ℝ:=fun h t=>h⁻¹*(holeAbsoluteMode (g+h) u t-holeAbsoluteMode g u t)
  have M(h:ℝ):Measurable (F h):=
    measurable_const.mul ((holeAbsoluteMode_meas (g+h) u).sub (holeAbsoluteMode_meas g u))
  have D:Tendsto (fun h=>∫t in Ioi (0:ℝ),F h t) (𝓝[≠] 0)
      (𝓝 (∫t in Ioi (0:ℝ),holeEcouplingJet g u t)):=by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound:=fun t=>absoluteCouplingCap g u*((1+|t|)*holeWeight t))
    · exact Eventually.of_forall (fun h=>(M h).aestronglyMeasurable)
    · filter_upwards [actual_absolute_mode_slope_uniform g u] with h H
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      rw [Real.norm_eq_abs]
      exact H t T
    · exact holeWeight_linear_L1.const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      exact (actual_absolute_mode_jet g u T).tendsto_slope_zero
  apply D.congr
  intro h
  unfold F
  rw [integral_const_mul,integral_sub (actual_absolute_energy_L1 (g+h) u) (actual_absolute_energy_L1 g u)]
  rfl

theorem actual_hole_energy_g_jet(g u:ℝ):
    HasDerivAt (fun a=>scalarHoleEnergy a u)
      (16*g*(∫t in Ioi (0:ℝ),holeAbsoluteMode g u t)+
        8*g^2*(∫t in Ioi (0:ℝ),holeEcouplingJet g u t)) g:=by
  have J:HasDerivAt (fun a:ℝ=>8*a^2) (16*g) g:=by
    convert ((hasDerivAt_id' g).pow 2).const_mul 8 using 1 <;>ring
  exact (J.mul (actual_absolute_energy_integral_g_jet g u)).const_add 1

#print axioms actual_absolute_energy_integral_g_jet
#print axioms actual_hole_energy_g_jet
end AdS5CFT4.Perturbative.BES.Cusp
