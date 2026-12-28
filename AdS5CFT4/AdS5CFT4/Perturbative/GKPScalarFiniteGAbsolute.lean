import AdS5CFT4.Perturbative.GKPScalarFiniteGCoupling

/-! Absolute scalar dispersion from the physical source projection,
Basso arXiv:1010.5237v2 Eq.4.5/App.B.6. Use the original J0-subtracted
thermal source, not a separate unweighted gamma-plus tail integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem J0_linear_deficit(x:ℝ):|bessel0 x-1|≤2* |x|:=by
  by_cases H:|x|≤1
  · have A:=bessel0_deficit x
    rw [←sq_abs] at A
    exact A.trans (by nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr H)])
  · calc
      _≤|bessel0 x|+1:=by simpa only [abs_one] using abs_sub (bessel0 x) 1
      _≤2:=by linarith [bessel0_bound x]
      _≤2* |x|:=by linarith [not_le.mp H]

theorem absolute_energy_mode_bound(g u:ℝ){t:ℝ}(T:0<t):
    |(bessel0 (g*t)*exp (-t/2)-cos (u*t))/t|≤2* |g|+1/2+|u|:=by
  have E:exp (-t/2)≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have A:|exp (-t/2)-1|≤t/2:=by
    rw [abs_of_nonpos (sub_nonpos.mpr E)]
    linarith [Real.add_one_le_exp (-t/2)]
  have B:|1-cos (u*t)|≤|u| * t:=by
    have H:=cos_rapidity_bound u T
    rw [abs_div,abs_of_pos T] at H
    exact (div_le_iff₀ T).mp H
  have J:|(bessel0 (g*t)-1)*exp (-t/2)|≤2* |g| * t:=by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) E).trans ((J0_linear_deficit (g*t)).trans_eq (by rw [abs_mul,abs_of_pos T];ring))
  rw [abs_div,abs_of_pos T]
  apply (div_le_iff₀ T).mpr
  rw [show bessel0 (g*t)*exp (-t/2)-cos (u*t)=
    ((bessel0 (g*t)-1)*exp (-t/2)+(exp (-t/2)-1))+(1-cos (u*t)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add J A) B).trans_eq (by ring))

def holeAbsoluteMode(g u t:ℝ):ℝ:=
  physicalQuotient g (-t)*holeWeight t*((bessel0 (g*t)*exp (-t/2)-cos (u*t))/t)
def scalarHoleEnergy(g u:ℝ):ℝ:=1+8*g^2*(∫t in Ioi (0:ℝ),holeAbsoluteMode g u t)

theorem holeAbsoluteMode_meas(g u:ℝ):Measurable (holeAbsoluteMode g u):=by
  unfold holeAbsoluteMode
  have C:Measurable holeWeight:=by unfold holeWeight;fun_prop
  have D:Continuous (fun t:ℝ=>bessel0 (g*t)):=
    continuous_bessel0.comp (by fun_prop)
  exact (((physicalQuotient g).continuous.measurable.comp measurable_neg).mul C).mul
    (((D.measurable.mul (by fun_prop)).sub (by fun_prop)).div measurable_id)

theorem actual_absolute_energy_L1(g u:ℝ):IntegrableOn (holeAbsoluteMode g u) (Ioi (0:ℝ)):=by
  apply (holeWeight_L1.const_mul (‖physicalQuotient g‖*(2* |g|+1/2+|u|))).mono'
  · exact (holeAbsoluteMode_meas g u).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold holeAbsoluteMode
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    have B:|physicalQuotient g (-t)|≤‖physicalQuotient g‖:=by simpa [Real.norm_eq_abs] using (physicalQuotient g).norm_coe_le_norm (-t)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right B (holeWeight_nonneg T))
      (absolute_energy_mode_bound g u T) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (holeWeight_nonneg T))).trans_eq (by ring)

theorem actual_absolute_energy_source(g u:ℝ):
    scalarHoleEnergy g u=1+(∫t in Ioi (0:ℝ),
      (gammaPlus g t-gammaMinus g t)/t/(exp t-1)*(exp (t/2)*cos (u*t)-bessel0 (g*t))):=by
  unfold scalarHoleEnergy
  rw [←integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  change 0<t at T
  change 8*g^2*holeAbsoluteMode g u t=(gammaPlus g t-gammaMinus g t)/t/(exp t-1)*(exp (t/2)*cos (u*t)-bessel0 (g*t))
  rw [actual_gamma_diff]
  unfold holeAbsoluteMode holeWeight
  have E:exp t-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne'
  have H:exp (t/2)*exp (-t/2)=1:=by rw [←exp_add,show t/2+ -t/2=0 by ring,exp_zero]
  have U:exp (t/2)*(bessel0 (g*t)*exp (-t/2)-cos (u*t))=
      bessel0 (g*t)-exp (t/2)*cos (u*t):=by
    linear_combination bessel0 (g*t)*H
  calc
    _=8*g^2*physicalQuotient g (-t)*(exp (t/2)*(bessel0 (g*t)*exp (-t/2)-cos (u*t)))/(exp t-1):=by field_simp [T.ne',E] <;>ring
    _=_:=by rw [U];field_simp [T.ne',E] <;>ring

theorem actual_relative_is_energy_difference(g u:ℝ):
    scalarHoleEnergy g u-scalarHoleEnergy g 0=holeEnergyDifference g u:=by
  unfold scalarHoleEnergy holeEnergyDifference
  rw [show 1+8*g^2*(∫t in Ioi (0:ℝ),holeAbsoluteMode g u t)-
    (1+8*g^2*(∫t in Ioi (0:ℝ),holeAbsoluteMode g 0 t))=
    8*g^2*((∫t in Ioi (0:ℝ),holeAbsoluteMode g u t)-(∫t in Ioi (0:ℝ),holeAbsoluteMode g 0 t)) by ring,
    ←integral_sub (actual_absolute_energy_L1 g u) (actual_absolute_energy_L1 g 0)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  change holeAbsoluteMode g u t-holeAbsoluteMode g 0 t=holeErelative g u t
  unfold holeAbsoluteMode holeErelative
  simp only [zero_mul,cos_zero]
  ring

theorem actual_absolute_energy_integral_cont(g u:ℝ):
    Tendsto (fun a=>∫t in Ioi (0:ℝ),holeAbsoluteMode a u t) (𝓝 g)
      (𝓝 (∫t in Ioi (0:ℝ),holeAbsoluteMode g u t)):=by
  let C:=vacuumLocalCap g
  let D:=2*(|g|+1)+1/2+|u|
  have C0:0≤C:=vacuumLocalCap_nonneg g
  have B:∀ᶠ a in 𝓝 g,|a| < |g|+1:=
    continuous_abs.continuousAt.tendsto (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t=>C*D*holeWeight t)
  · exact Eventually.of_forall (fun a=>(actual_absolute_energy_L1 a u).aestronglyMeasurable)
  · filter_upwards [actual_vacuum_locally_bounded g,B] with a A B1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold holeAbsoluteMode
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
    have L:2* |a|+1/2+|u|≤D:=by unfold D;linarith only [B1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (A (-t)) (holeWeight_nonneg T))
      ((absolute_energy_mode_bound a u T).trans L) (abs_nonneg _) (mul_nonneg C0 (holeWeight_nonneg T))).trans_eq (by ring)
  · exact holeWeight_L1.const_mul _
  · apply ae_of_all _
    intro t
    have J:Continuous (fun a:ℝ=>bessel0 (a*t)):=continuous_bessel0.comp (by fun_prop)
    have T:=(((J.continuousAt (x:=g)).tendsto.mul_const (exp (-t/2))).sub_const (cos (u*t))).div_const t
    exact ((actual_quotient_cont g (-t)).mul_const (holeWeight t)).mul T

theorem actual_scalar_hole_energy_cont(u:ℝ):Continuous (fun g=>scalarHoleEnergy g u):=by
  apply continuous_iff_continuousAt.mpr
  intro g
  unfold ContinuousAt scalarHoleEnergy
  exact ((show Continuous (fun a:ℝ=>8*a^2) by fun_prop).continuousAt.tendsto.mul (actual_absolute_energy_integral_cont g u)).const_add 1

#print axioms actual_absolute_energy_source
#print axioms actual_scalar_hole_energy_cont
end AdS5CFT4.Perturbative.BES.Cusp
