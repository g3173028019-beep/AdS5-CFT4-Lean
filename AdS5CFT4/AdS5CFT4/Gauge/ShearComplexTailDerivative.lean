import AdS5CFT4.Gauge.ShearComplexKernelParameter
import Mathlib.Topology.UniformSpace.UniformApproximation
/-! Actual parameter derivative of the horizon tail in the continuous
sup-norm radial space. Its continuity at the compactified horizon
follows from uniform convergence of genuine complex difference
quotients; no assertion of continuity of the two separately divergent
endpoint factors is made. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter MeasureTheory RealFrequency
open AdS5CFT4.Gauge.BulkSound (S)
open scoped Topology
theorem re_add_pos_of_small {q h:ℂ} (hq:0<q.re) (hh:‖h‖≤q.re/2):0<(q+h).re:=by
  rw [Complex.add_re]
  have N:=Complex.abs_re_le_norm h
  have N':-‖h‖≤h.re:=by linarith [neg_abs_le h.re]
  linarith
def tailDifference (q h:ℂ) (B:Band) (U:S) (t:ℝ):ℂ:=(growTailC (q+h) B U t-growTailC q B U t)/h
theorem quotient_bound {q h:ℂ} (hq:0<q.re) (hh:‖h‖≤q.re/2) (hn:h≠0) (B:Band) (U:S)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    dist (derivativeTail q B U t) (tailDifference q h B U t)≤(24/(q.re)^2*cap B U)*‖h‖:=by
  have A:=derivativeTail_remainder hq hh B U ht
  have z:0<‖h‖:=norm_pos_iff.mpr hn
  rw [dist_comm,dist_eq_norm]
  have E:tailDifference q h B U t-derivativeTail q B U t=
      (growTailC (q+h) B U t-growTailC q B U t-h*derivativeTail q B U t)/h:=by
    unfold tailDifference;field_simp [hn]
  rw [E,norm_div]
  have B0:24*‖h‖^2/(q.re)^2*cap B U*(1-t)≤24*‖h‖^2/(q.re)^2*cap B U:=
    mul_le_of_le_one_right (by positivity [cap_nonneg B U]) (by linarith [ht.1])
  calc _≤(24*‖h‖^2/(q.re)^2*cap B U)/‖h‖:=div_le_div_of_nonneg_right (A.trans B0) z.le
    _=_:=by field_simp [hq.ne',z.ne'] <;>ring
theorem tail_uniform_derivative {q:ℂ} (hq:0<q.re) (B:Band) (U:S):
    TendstoUniformlyOn (fun h=>tailDifference q h B U) (derivativeTail q B U) (𝓝[≠] (0:ℂ)) (Icc (0:ℝ) 1):=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  have N:Tendsto (fun h:ℂ=>‖h‖) (𝓝[≠] (0:ℂ)) (𝓝 0):=by
    simpa only [norm_zero] using (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  have C:=(N.const_mul (24/(q.re)^2*cap B U));simp only [mul_zero] at C
  filter_upwards [self_mem_nhdsWithin,N.eventually (Iio_mem_nhds (show 0<q.re/2 by positivity)),C.eventually (Iio_mem_nhds ep)] with h hn hh he
  intro t ht
  exact (quotient_bound hq hh.le (show h≠0 from hn) B U ht).trans_lt he
theorem derivativeTail_cont {q:ℂ} (hq:0<q.re) (B:Band) (U:S):
    ContinuousOn (derivativeTail q B U) (Icc (0:ℝ) 1):=by
  apply (tail_uniform_derivative hq B U).continuousOn
  have N:Tendsto (fun h:ℂ=>‖h‖) (𝓝[≠] (0:ℂ)) (𝓝 0):=by
    simpa only [norm_zero] using (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  have A:∀ᶠ h:ℂ in 𝓝[≠] (0:ℂ),ContinuousOn (tailDifference q h B U) (Icc (0:ℝ) 1):=by
    filter_upwards [N.eventually (Iio_mem_nhds (show 0<q.re/2 by positivity))] with h p
    unfold tailDifference
    exact ((growTailC_cont (re_add_pos_of_small hq p.le) B U).sub (growTailC_cont hq B U)).div_const _
  exact A.frequently
def growDmap (q:ℂ) (h:0<q.re) (B:Band) (U:S):S:=
  ⟨fun t=>derivativeTail q B U t,continuousOn_iff_continuous_restrict.mp (derivativeTail_cont h B U)⟩
def growMap (q:ℂ) (h:0<q.re) (B:Band) (U:S):S:=
  ⟨fun t=>growTailC q B U t,continuousOn_iff_continuous_restrict.mp (growTailC_cont h B U)⟩
theorem grow_map_taylor {q h:ℂ} (p:0<q.re) (z:‖h‖≤q.re/2) (B:Band) (U:S):
    ‖growMap (q+h) (re_add_pos_of_small p z) B U-growMap q p B U-h•growDmap q p B U‖≤24*‖h‖^2/(q.re)^2*cap B U:=by
  apply (ContinuousMap.norm_le _ (by positivity [cap_nonneg B U])).mpr
  intro t
  change ‖growTailC (q+h) B U t-growTailC q B U t-h*derivativeTail q B U t‖≤_
  refine (derivativeTail_remainder p z B U t.property).trans ?_
  exact mul_le_of_le_one_right (by positivity [cap_nonneg B U]) (by linarith [t.property.1])
#print axioms derivativeTail_cont
#print axioms grow_map_taylor
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

