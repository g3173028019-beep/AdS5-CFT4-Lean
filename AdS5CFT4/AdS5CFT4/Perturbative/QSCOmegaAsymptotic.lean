import AdS5CFT4.Perturbative.QSCOmegaCauchyLimits

/-! Exact ±∞ constants of the actual physical coth cut
integral, with sign fixed independently by its measured
real Cauchy representation. These are Eq.(3.11) of
1504.06640v3, not conventions imposed to fit Eq.(3.12). -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem expReal_tendsto_top:Tendsto expReal atTop atTop:=by
  unfold expReal
  exact Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by positivity:(0:ℝ)<2*π)).mpr tendsto_id)

theorem expReal_tendsto_bot:Tendsto expReal atBot (𝓝 0):=by
  unfold expReal
  exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by positivity:(0:ℝ)<2*π)).mpr tendsto_id)

theorem actual_omega_top(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g)):
    Tendsto (fun t:ℝ=>rawOmega g f (t:ℂ)) atTop (𝓝 (sourceMoment g f)):=by
  have C:=(cauchy_top g G f F).comp expReal_tendsto_top
  have H:= (C.const_mul (I/(2*π))).const_add (sourceMoment g f)
  simp only [mul_zero,add_zero,Function.comp_def] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (2*g)] with t T
  have Z:OffCut g (expCoord (t:ℂ)):=by
    intro y Y E
    rw [expCoord_real] at E
    have A:=Complex.ofReal_injective E
    exact not_lt_of_ge Y.2 (by rw [←A];exact expReal_strictMono T)
  rw [actual_omega_cauchy g G f F _ Z,expCoord_real]

theorem actual_omega_bot(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g)):
    Tendsto (fun t:ℝ=>rawOmega g f (t:ℂ)) atBot (𝓝 (-sourceMoment g f)):=by
  have C:=(cauchy_zero g G f F).comp expReal_tendsto_bot
  have H:= (C.const_mul (I/(2*π))).const_add (sourceMoment g f)
  have L:sourceMoment g f+I/(2*π)*cauchy g f 0= -sourceMoment g f:=by
    rw [cauchy_zero_exact g G f]
    unfold sourceMoment
    field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero] <;> ring
  rw [L] at H
  apply H.congr'
  filter_upwards [eventually_lt_atBot (-2*g)] with t T
  have Z:OffCut g (expCoord (t:ℂ)):=by
    intro y Y E
    rw [expCoord_real] at E
    have A:=Complex.ofReal_injective E
    exact not_lt_of_ge Y.1 (by rw [←A];exact expReal_strictMono T)
  rw [actual_omega_cauchy g G f F _ Z,expCoord_real]
  rfl

theorem actual_omega_constants(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))(k:ℂ):
    Tendsto (fun t:ℝ=>rawOmega g f (t:ℂ)+k) atTop (𝓝 (k+sourceMoment g f)) ∧
    Tendsto (fun t:ℝ=>rawOmega g f (t:ℂ)+k) atBot (𝓝 (k-sourceMoment g f)):=by
  constructor
  · simpa only [add_comm] using (actual_omega_top g G f F).add_const k
  · simpa only [sub_eq_add_neg,add_comm] using (actual_omega_bot g G f F).add_const k

#print axioms actual_omega_top
#print axioms actual_omega_bot
#print axioms actual_omega_constants
end AdS5CFT4.Perturbative.QSC.Omega
