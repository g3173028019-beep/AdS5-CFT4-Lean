import AdS5CFT4.Gauge.ThermalBallTrialBound
import AdS5CFT4.Gauge.ThermalBallMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Genuine absolutely convergent vacuum-subtracted polar trial
area, with actual dominated convergence of the rationalized second
response. The physical first coefficient is 1/10 and second coefficient
−1/525 in the 4πL³ area normalization. This is a real trial surface
bound, not an assertion of existence of the exact nonlinear RT minimizer. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Set Filter MeasureTheory
open scoped Topology
theorem fexp_cont (m:ℝ):Continuous (Fexp m):=by unfold Fexp shape;fun_prop
theorem trialSecond_cont {m:ℝ} (hm:0<m) (mh:m≤1/2):
    ContinuousOn (trialSecond m) (Ioo (0:ℝ) 1):=by
  have A:ContinuousOn angularWeight (Ioo (0:ℝ) 1):=angle_cont.continuousOn.div (continuous_id.pow 3).continuousOn
    (fun t ht=>pow_ne_zero _ ht.1.ne')
  have V:Continuous shapeD:=by unfold shapeD;fun_prop
  have B:Continuous linCoeff:=by unfold linCoeff;fun_prop
  have E:=fexp_cont m
  have M:ContinuousOn (middleCoeff m) (Ioo (0:ℝ) 1):=by
    unfold middleCoeff
    have N:Continuous (fun t:ℝ=>(2*t*shapeD t+m*t^2*(shapeD t)^2)*Fexp m t+
      (Fexp m t-1)/m+t^4*Fexp m t):=by fun_prop
    have K:Continuous (fun t:ℝ=>1-m*t^4*Fexp m t):=by fun_prop
    apply N.continuousOn.div K.continuousOn
    intro t ht
    have F:massLoad m t (trial m t)=m*t^4*Fexp m t:=by unfold massLoad trial Fexp;rw [show 4*(m*shape t)=4*m*shape t by ring];ring
    have H:massLoad m t (trial m t)≤m:=(load_le hm.le ht).2
    rw [F] at H
    exact (show 0<1-m*t^4*Fexp m t by linarith).ne'
  have Q:ContinuousOn (quadraticInside m) (Ioo (0:ℝ) 1):=by
    unfold quadraticInside
    exact ((continuous_const.sub (continuous_id.pow 2)).continuousOn.mul
      ((V.pow 2).continuousOn.add ((continuous_id.pow 4).continuousOn.mul M)))
  have G:ContinuousOn (trialG m) (Ioo (0:ℝ) 1):=by
    apply ContinuousOn.congr ((continuous_const.add (B.const_mul m)).continuousOn.add (Q.const_mul (m^2)))
    intro t ht
    exact exact_trialG hm mh ht
  have S:ContinuousOn (fun t=>sqrt (trialG m t)+1) (Ioo (0:ℝ) 1):=G.sqrt.add continuousOn_const
  have P(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):sqrt (trialG m t)+1≠0:=by positivity
  have R:ContinuousOn (residual2 m) (Ioo (0:ℝ) 1):=by
    unfold residual2
    exact (Q.div S P).sub
      ((B.continuousOn.mul (B.continuousOn.add (Q.const_mul m))).div ((S.pow 2).const_mul 2)
      (fun t ht=>show 2*(sqrt (trialG m t)+1)^2≠0 by positivity))
  exact A.mul R
theorem trial_second_integrable {m:ℝ} (hm:0<m) (mh:m≤1/2):
    IntegrableOn (trialSecond m) (Ioo (0:ℝ) 1):=by
  have I:IntegrableOn (fun t:ℝ=>20*t) (Ioo (0:ℝ) 1):=
    ((continuous_id.const_mul 20).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  apply I.mono' ((trialSecond_cont hm mh).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
  exact trial_second_majorant hm mh ht
theorem actual_trial_second_integral:
    Tendsto (fun m:ℝ=>∫t:ℝ in Ioo 0 1,trialSecond m t) (𝓝[>] (0:ℝ)) (𝓝 (-1/525)):=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have near:∀ᶠ m in 𝓝[>] (0:ℝ),0<m ∧ m≤1/2:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1/2))] with m hm h2
    exact ⟨hm,h2.le⟩
  have I:Integrable (fun t:ℝ=>20*t) μ:=
    ((continuous_id.const_mul 20).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have T:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=trialSecond) (f:=density0)
    (fun t=>20*t) (near.mono fun m h=>(trialSecond_cont h.1 h.2).aestronglyMeasurable measurableSet_Ioo)
    (near.mono fun m hm=>by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
      exact trial_second_majorant hm.1 hm.2 ht)
    I (by filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht;exact second_density_point ht)
  exact density0_integral ▸ T
def trialAreaExcess (m:ℝ):ℝ:=∫t:ℝ in Ioo 0 1,trialExcess m t
theorem firstDensity_integrable:IntegrableOn firstDensity (Ioo (0:ℝ) 1):=by
  have I:IntegrableOn (moment 0) (Ioo (0:ℝ) 1):=
    (moment_cont 0).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply (I.div_const 2).congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
  exact (firstDensity_poly ht).symm
theorem trialAreaExcess_exact {m:ℝ} (hm:0<m) (mh:m≤1/2):
    trialAreaExcess m=m/10+m^2*(∫t:ℝ in Ioo 0 1,trialSecond m t):=by
  unfold trialAreaExcess
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht=>exact_trial_excess hm mh ht),
      integral_add (firstDensity_integrable.const_mul m) ((trial_second_integrable hm mh).const_mul (m^2)),
      integral_const_mul,integral_const_mul,firstDensity_integral]
  ring
theorem actual_trial_area_quadratic:
    Tendsto (fun m:ℝ=>(trialAreaExcess m-m/10)/m^2) (𝓝[>] (0:ℝ)) (𝓝 (-1/525)):=by
  apply actual_trial_second_integral.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1/2))] with m hm h2
  rw [trialAreaExcess_exact hm h2.le]
  have hm0 : m ≠ 0 := (show 0<m from hm).ne'
  field_simp [hm0] <;> ring
theorem trial_relative_entropy_lower_coefficient:
    Tendsto (fun m:ℝ=>(m/10-trialAreaExcess m)/m^2) (𝓝[>] (0:ℝ)) (𝓝 (1/525)):=by
  have A:=actual_trial_area_quadratic.neg
  have A' : Tendsto (fun m => -((trialAreaExcess m-m/10)/m^2)) (𝓝[>] (0:ℝ)) (𝓝 (1/525)) := by convert A using 1 <;> norm_num
  apply A'.congr'
  filter_upwards with m
  change -((trialAreaExcess m-m/10)/m^2)=(m/10-trialAreaExcess m)/m^2
  ring
#print axioms actual_trial_second_integral
#print axioms actual_trial_area_quadratic
#print axioms trial_relative_entropy_lower_coefficient
end AdS5CFT4.Gauge.ThermalBall
