import AdS5CFT4.Localization.ExteriorDiluteFirstMeasured
import AdS5CFT4.Localization.ExteriorDiluteSU
/-! Fixed exterior degree: the exact removed Gaussian center is one
order smaller than the first physical collision correction. This is
a fixed 't Hooft coupling, fixed k statement, not the D5 saddle at
finite k/N or a moving strong-coupling limit. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.ExteriorDilute

lemma fixed_charge_scale(k:ℕ):Tendsto (fun N:ℕ=>(k:ℝ)^2/(N:ℝ)) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma fixed_center_scaled(u:ℝ)(k:ℕ):
    Tendsto (fun N:ℕ=>(N:ℝ)*centerExponent N k u) atTop (𝓝 0):=by
  have T:Tendsto (fun N:ℕ=>-((k:ℝ)^2-k)*u/2/(N:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  unfold centerExponent
  field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne']
  <;> ring

lemma fixed_center_deficit(u:ℝ)(U:0≤u)(k:ℕ):
    Tendsto (fun N:ℕ=>(N:ℝ)*(1-exp (centerExponent N k u))) atTop (𝓝 0):=by
  have T: Tendsto (fun N:ℕ=>-(N:ℝ)*centerExponent N k u) atTop (𝓝 0):=by
    simpa only [neg_mul,neg_zero] using (fixed_center_scaled u k).neg
  have Q: (k:ℝ)≤(k:ℝ)^2:=by
    rcases Nat.eq_zero_or_pos k with H|H
    · simp [H]
    · have K:(1:ℝ)≤k:=by exact_mod_cast H
      nlinarith [mul_nonneg (sub_nonneg.mpr K) (show (0:ℝ)≤k by positivity)]
  apply squeeze_zero' _ _ T
  · exact Eventually.of_forall (fun N=>mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr Q)) U) (by positivity)))))
  · exact Eventually.of_forall (fun N=>by
      have A:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (centerExponent N k u)) (Nat.cast_nonneg N : (0:ℝ)≤N)
      nlinarith only [A])

theorem actual_first_correction_SU(u:ℝ)(U:0≤u)(k:ℕ):
    Tendsto (fun N:ℕ=>(N:ℝ)*(ratioSU N k u-1)) atTop
      (𝓝 (((k:ℝ)*((k:ℝ)-1)/2)*(1-collisionCoeff u))):=by
  have R:=dilute_U_limit u U (fun _=>k) (fixed_charge_scale k) (eventually_ge_atTop k)
  have T:=(actual_first_correction u U k).sub ((fixed_center_deficit u U k).mul R)
  rw [zero_mul,sub_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop k] with N N0 K
  rw [exact_ratioSU N0 K U]
  change (N:ℝ)*(ratioU N k u-1)-(N:ℝ)*(1-exp (centerExponent N k u))*ratioU N k u=_
  ring

#print axioms actual_first_correction_SU
end AdS5CFT4.Localization.ExteriorDilute
