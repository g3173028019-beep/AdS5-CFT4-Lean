import AdS5CFT4.Perturbative.GKPScalarFiniteGWeight
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Literal Basso Eq.4.6 rapidity functions and actual derivative of
the nonprotected scalar-hole momentum. The zero-rapidity energy
baseline is subtracted rather than claimed to have been integrated
from the bare gamma-plus tail. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_GKP_momentum_source(g u:ℝ):
    holeMomentum g u=2*u-
      (∫t in Ioi (0:ℝ),(gammaPlus g t+gammaMinus g t)/t/(exp t-1)*exp (t/2)*sin (u*t)):=by
  unfold holeMomentum
  rw [←integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  change 0<t at T
  change 8*g^2*holePcorrection g u t=(gammaPlus g t+gammaMinus g t)/t/(exp t-1)*exp (t/2)*sin (u*t)
  rw [actual_gamma_sum]
  unfold holePcorrection holeWeight
  have E:exp t-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne'
  field_simp [T.ne',E]
  <;>ring

theorem actual_GKP_energy_relative_source(g u:ℝ):
    holeEnergyDifference g u=
      (∫t in Ioi (0:ℝ),(gammaPlus g t-gammaMinus g t)/t/(exp t-1)*exp (t/2)*(cos (u*t)-1)):=by
  unfold holeEnergyDifference
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  change 0<t at T
  change 8*g^2*holeErelative g u t=(gammaPlus g t-gammaMinus g t)/t/(exp t-1)*exp (t/2)*(cos (u*t)-1)
  rw [actual_gamma_diff]
  unfold holeErelative holeWeight
  have E:exp t-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne'
  field_simp [T.ne',E]
  <;>ring

theorem holeP_odd(g u:ℝ):holeMomentum g (-u)= -holeMomentum g u:=by
  unfold holeMomentum holePcorrection
  simp only [neg_mul,sin_neg,neg_div,mul_neg,integral_neg]
  ring

theorem holeE_even(g u:ℝ):holeEnergyDifference g (-u)=holeEnergyDifference g u:=by
  unfold holeEnergyDifference holeErelative
  simp only [neg_mul,cos_neg]

def holePder(g u t:ℝ):ℝ:=physicalQuotient g t*holeWeight t*cos (u*t)

theorem holeP_jet(g u:ℝ){t:ℝ}(T:0<t):
    HasDerivAt (fun a=>holePcorrection g a t) (holePder g u t) u:=by
  have A:=((hasDerivAt_id u).mul_const t).sin |>.div_const t
  have D:=A.const_mul (physicalQuotient g t*holeWeight t)
  unfold holePcorrection holePder
  convert D using 1
  · funext a
    rfl
  · simp only [id_eq,one_mul]
    field_simp [T.ne']

theorem holePder_bound(g u:ℝ){t:ℝ}(T:0<t):
    ‖holePder g u t‖≤‖physicalQuotient g‖*holeWeight t:=by
  unfold holePder
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (holeWeight_nonneg T)]
  have B:|physicalQuotient g t|≤‖physicalQuotient g‖:=by simpa [Real.norm_eq_abs] using (physicalQuotient g).norm_coe_le_norm t
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (holeWeight_nonneg T)) (abs_cos_le_one _)).trans
    (mul_le_mul_of_nonneg_right B (holeWeight_nonneg T))

theorem actual_GKP_momentum_derivative(g u:ℝ):
    HasDerivAt (holeMomentum g) (2-8*g^2*(∫t in Ioi (0:ℝ),holePder g u t)) u:=by
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=holePcorrection g) (F':=holePder g)
    (bound:=fun t=>‖physicalQuotient g‖*holeWeight t) (univ_mem (f:=𝓝 u))
    (Eventually.of_forall (fun a=>(show Measurable (holePcorrection g a) by
      unfold holePcorrection
      have C:Measurable holeWeight:=by unfold holeWeight;fun_prop
      exact ((physicalQuotient g).continuous.measurable.mul C).mul (by fun_prop)).aestronglyMeasurable))
    (holeP_L1 g u)
    (show AEStronglyMeasurable (holePder g u) (volume.restrict (Ioi (0:ℝ))) by
      unfold holePder
      have C:Measurable holeWeight:=by unfold holeWeight;fun_prop
      exact (((physicalQuotient g).continuous.measurable.mul C).mul (by fun_prop)).aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T;exact fun a _=>holePder_bound g a T)
    (holeWeight_L1.const_mul ‖physicalQuotient g‖)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T;exact fun a _=>holeP_jet g a T)
  have D:=((hasDerivAt_id u).const_mul 2).sub (H.2.const_mul (8*g^2))
  convert D using 1
  · funext a;rfl
  · ring

#print axioms actual_GKP_momentum_source
#print axioms actual_GKP_energy_relative_source
#print axioms actual_GKP_momentum_derivative
end AdS5CFT4.Perturbative.BES.Cusp
