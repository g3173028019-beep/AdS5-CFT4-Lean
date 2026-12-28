import AdS5CFT4.Perturbative.GKPScalarUVReference
import AdS5CFT4.Perturbative.GKPScalarUVFourier

/-! Same true scalar-hole branch: the high-rapidity logarithm and
momentum phase are determined by the actual all-finite-g cusp
observable, using only genuine convergent subtractions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem UV_cos_L1(g u:ℝ):
    IntegrableOn (fun t=>uvRemainder g true t*cos (u*t)) (Ioi 0):=by
  apply (uvRemainder_L1 g true).norm.mono'
  · exact ((uvRemainder_L1 g true).aestronglyMeasurable.mul (by fun_prop))
  · filter_upwards with t
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem UV_sin_L1(g u:ℝ):
    IntegrableOn (fun t=>uvRemainder g false t*sin (u*t)) (Ioi 0):=by
  apply (uvRemainder_L1 g false).norm.mono'
  · exact ((uvRemainder_L1 g false).aestronglyMeasurable.mul (by fun_prop))
  · filter_upwards with t
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem true_UV_energy_subtraction(g u:ℝ):
    scalarHoleEnergy g u-cusp g/4*log (1+u^2)=scalarHoleEnergy g 0+
      8*g^2*((∫t in Ioi (0:ℝ),uvRemainder g true t)-
             (∫t in Ioi (0:ℝ),uvRemainder g true t*cos (u*t))):=by
  have L:(∫t in Ioi (0:ℝ),holeErelative g u t) =
    (∫t in Ioi (0:ℝ),physicalQuotient g 0*uvRefCos u t+
      (uvRemainder g true t-uvRemainder g true t*cos (u*t))):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold holeErelative uvRemainder uvRefCos
    simp only [ite_true]
    ring
  have T:IntegrableOn (fun t=>uvRemainder g true t-uvRemainder g true t*cos (u*t)) (Ioi 0):=
    (uvRemainder_L1 g true).sub (UV_cos_L1 g u)
  rw [integral_add ((uvRefCos_L1 u).const_mul (physicalQuotient g 0)) T,
      integral_const_mul,uv_actual_ref_cos,integral_sub (uvRemainder_L1 g true) (UV_cos_L1 g u)] at L
  have A:=actual_relative_is_energy_difference g u
  unfold holeEnergyDifference at A
  rw [L] at A
  unfold cusp
  linear_combination A

theorem true_UV_momentum_subtraction(g u:ℝ):
    holeMomentum g u-2*u= -8*g^2*(physicalQuotient g 0*arctan u+
      ∫t in Ioi (0:ℝ),uvRemainder g false t*sin (u*t)):=by
  have L:(∫t in Ioi (0:ℝ),holePcorrection g u t) =
    (∫t in Ioi (0:ℝ),physicalQuotient g 0*uvRefSin u t+uvRemainder g false t*sin (u*t)):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold holePcorrection uvRemainder uvRefSin
    simp only [Bool.false_eq_true,ite_false]
    ring
  rw [integral_add ((uvRefSin_L1 u).const_mul (physicalQuotient g 0)) (UV_sin_L1 g u),
    integral_const_mul,uv_actual_ref_sin] at L
  unfold holeMomentum
  rw [L]
  ring

theorem uv_log_reference_limit:
    Tendsto (fun u:ℝ=>log (1+u^2)-2*log u) atTop (𝓝 0):=by
  have T:Tendsto (fun u:ℝ=>u^2) atTop atTop:=tendsto_pow_atTop (by norm_num)
  have H:=(tendsto_log_comp_add_sub_log 1).comp T
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u U
  change log (u^2+1)-log (u^2)=_
  rw [log_pow,add_comm (u^2) 1]
  norm_num

theorem actual_scalar_hole_UV(g:ℝ):
    Tendsto (fun u=>scalarHoleEnergy g u-cusp g/2*log u) atTop
      (𝓝 (scalarHoleEnergy g 0+8*g^2*(∫t in Ioi (0:ℝ),uvRemainder g true t))) ∧
    Tendsto (fun u=>holeMomentum g u-2*u) atTop (𝓝 (-Real.pi*cusp g/4)):=by
  have C:=true_uv_cos_decay g true
  have T:=((C.const_sub (∫t in Ioi (0:ℝ),uvRemainder g true t)).const_mul (8*g^2)).const_add (scalarHoleEnergy g 0)
  rw [sub_zero] at T
  have U:=T.add (uv_log_reference_limit.const_mul (cusp g/4))
  rw [mul_zero,add_zero] at U
  constructor
  · apply U.congr
    intro u
    change scalarHoleEnergy g 0+8*g^2*((∫t in Ioi (0:ℝ),uvRemainder g true t)-
      (∫t in Ioi (0:ℝ),uvRemainder g true t*cos (u*t)))+
      cusp g/4*(log (1+u^2)-2*log u)=_
    rw [←true_UV_energy_subtraction]
    ring
  · have S:=true_uv_sin_decay g false
    have A:=((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (physicalQuotient g 0)).add S
    rw [add_zero] at A
    have D:=A.const_mul (-8*g^2)
    rw [show -8*g^2*(physicalQuotient g 0*(Real.pi/2))= -Real.pi*cusp g/4 by unfold cusp;ring] at D
    apply D.congr
    intro u
    exact (true_UV_momentum_subtraction g u).symm

#print axioms actual_scalar_hole_UV
end AdS5CFT4.Perturbative.BES.Cusp
