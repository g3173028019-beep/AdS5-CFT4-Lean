import AdS5CFT4.Protected.TenGreenLocalFlatAngularIntegral
/-! Evaluate the cosine characteristic function on the actual
ordinary R5 unit sphere, not an assigned scalar angular law.
The independent S4 and S3 measured areas fix the ratio. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local.Axis
open Real Set Filter MeasureTheory
open scoped ENNReal

def axisCos(η:ℝ)(u:Sphere4):ℝ:=cos (η*u.val 0)

lemma axis_continuous(η:ℝ):Continuous (axisCos η):=by
 unfold axisCos;fun_prop
lemma axis_integrable(η:ℝ):Integrable (axisCos η) angularMeasure:=by
 letI:CompactSpace Sphere4:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:V5) 1)
 exact (axis_continuous η).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma actual_spectator_area:spectatorArea.toReal=2*π^2:=by
 change ((volume:Measure E4).toSphere).real univ=_
 rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ E4=4 by simp [E4]]
 unfold Measure.real
 rw [InnerProductSpace.volume_ball_of_dim_even (k:=2) (show Module.finrank ℝ E4=2*2 by simp [E4]) _ _]
 norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^2/2)] <;>ring

lemma weighted_nonneg{η θ:ℝ}(hθ:θ∈Ioo (0:ℝ) π):0≤sin θ^3*(cos (η*cos θ)+1):=by
 exact mul_nonneg (pow_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le _) (by linarith [neg_one_le_cos (η*cos θ)])

lemma measured_positive_angle(η:ℝ):
 (∫u:Sphere4,axisCos η u+1 ∂angularMeasure)=
  2*π^2*(∫ θ in Ioo (0:ℝ) π,sin θ^3*(cos (η*cos θ)+1)):=by
 let f:=fun t:ℝ=>ENNReal.ofReal (cos (η*t)+1)
 have fm:Measurable f:=by unfold f;fun_prop
 have J:=actual_sphere_angular_measure f fm
 have L:Integrable (fun u:Sphere4=>axisCos η u+1) angularMeasure:=(axis_integrable η).add (integrable_const 1)
 have LP(u:Sphere4):0≤axisCos η u+1:=by
   unfold axisCos
   linarith [neg_one_le_cos (η*u.val 0)]
 have LN:0≤∫u:Sphere4,axisCos η u+1 ∂angularMeasure:=integral_nonneg LP
 have R:IntegrableOn (fun θ:ℝ=>sin θ^3*(cos (η*cos θ)+1)) (Ioo 0 π):=
   (by apply Continuous.intervalIntegrable;fun_prop :
    IntervalIntegrable (fun θ:ℝ=>sin θ^3*(cos (η*cos θ)+1)) volume 0 π).1.mono_set Ioo_subset_Ioc_self
 have RN:0≤∫ θ in Ioo (0:ℝ) π,sin θ^3*(cos (η*cos θ)+1):=
   integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo (fun θ hθ=>weighted_nonneg hθ))
 change (∫⁻u:Sphere4,ENNReal.ofReal (axisCos η u+1) ∂angularMeasure)=spectatorArea*angularMoment f at J
 rw [←ofReal_integral_eq_lintegral_ofReal L (Eventually.of_forall LP)] at J
 have W:angularMoment f=ENNReal.ofReal (∫ θ in Ioo (0:ℝ) π,sin θ^3*(cos (η*cos θ)+1)):=by
   unfold angularMoment f
   rw [ofReal_integral_eq_lintegral_ofReal R (ae_restrict_of_forall_mem measurableSet_Ioo (fun θ hθ=>weighted_nonneg hθ))]
   apply lintegral_congr_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
   rw [ENNReal.ofReal_mul (pow_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le _)]
 rw [W] at J
 have E:=congrArg ENNReal.toReal J
 rw [ENNReal.toReal_ofReal LN,ENNReal.toReal_mul,actual_spectator_area,ENNReal.toReal_ofReal RN] at E
 exact E

theorem true_flat_angular_average{η:ℝ}(hη:η≠0):
 (∫u:Sphere4,axisCos η u ∂angularMeasure)/sphere4Area=flatAngle η:=by
 have H:=measured_positive_angle η
 rw [integral_add (axis_integrable η) (integrable_const 1),integral_const,smul_eq_mul,mul_one,
   show angularMeasure.real univ=sphere4Area from rfl,true_area,
   actual_positive_angle_integral hη] at H
 rw [true_area]
 unfold flatAngle
 apply (div_eq_iff (show (8*π^2/3:ℝ)≠0 by positivity)).mpr
 -- direct linear readout of the genuinely measured positive shift
 field_simp [pi_ne_zero,hη] at H ⊢
 linear_combination (norm:=ring_nf) H/3

#print axioms measured_positive_angle
#print axioms true_flat_angular_average
end AdS5CFT4.Protected.TenGreen.Local.Axis
