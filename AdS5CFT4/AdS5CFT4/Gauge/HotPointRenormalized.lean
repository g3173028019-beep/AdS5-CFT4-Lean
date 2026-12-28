import AdS5CFT4.Gauge.HotPointWidth
/-! Actual cutoff-subtracted point-particle length. The deviation
from a×width is a uniformly bounded measured integral. Thus the
long-distance heavy-operator geodesic saddle has dimensionless
slope 1 at the horizon, not an exact finite-mass KG screening pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.HotPoint
open Real Set Filter MeasureTheory
open scoped Interval Topology
def excess(a z:ℝ):ℝ:=(sqrt z/sqrt (gap a z)-1)/(1-z)
theorem excess_bounds {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):
    -1≤excess a z∧excess a z≤0:=by
  have Z:0<z:=hz.1
  have Q:0<1-z:=sub_pos.mpr hz.2
  have G:0<gap a z:=gap_pos ha hz
  have P:1<a^4:=by simpa using pow_lt_pow_left₀ ha (by norm_num:0≤(1:ℝ)) (by decide:4≠0)
  have U:gap a z≤1:=by unfold gap;exact sub_le_self _ (by positivity)
  have V:z≤gap a z:=by
    unfold gap
    have W:(1-z)^2≤1-z:=by
      simpa [pow_two] using mul_le_of_le_one_right Q.le (show 1-z≤1 by linarith [hz.1])
    have T:(1-z)^2/a^4≤(1-z)^2:=div_le_self (sq_nonneg _) P.le
    linarith
  have A:sqrt (gap a z)≤1:=by simpa using sqrt_le_sqrt U
  have B:sqrt z≤sqrt (gap a z):=sqrt_le_sqrt V
  have C:z≤sqrt z:=by
    have W:z^2≤z:=by nlinarith [mul_nonneg Z.le (sub_nonneg.mpr hz.2.le)]
    have H:=sqrt_le_sqrt W
    rwa [sqrt_sq Z.le] at H
  have L:z≤sqrt z/sqrt (gap a z):=C.trans (le_div_self (sqrt_nonneg _) (sqrt_pos.mpr G) A)
  have R:sqrt z/sqrt (gap a z)≤1:=(div_le_one (sqrt_pos.mpr G)).2 B
  unfold excess
  constructor
  · apply (le_div_iff₀ Q).2;linarith
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr R) Q.le
theorem actual_excess {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):
    2*lengthDensity a z=2*a*slope a z+1/(1-z)+excess a z:=by
  have A:0<a:=by linarith
  have Q:0<1-z:=sub_pos.mpr hz.2
  have G:0<gap a z:=gap_pos ha hz
  unfold lengthDensity slope excess
  field_simp [A.ne',Q.ne',(sqrt_pos.mpr hz.1).ne',(sqrt_pos.mpr G).ne']
  nlinarith [sq_sqrt hz.1.le]
theorem excess_interval {a:ℝ}(ha:1<a):IntervalIntegrable (excess a) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),integrableOn_Ioc_iff_integrableOn_Ioo]
  have M:Measurable (excess a):=by unfold excess gap;fun_prop
  have C:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ioo (0:ℝ) 1):=(intervalIntegrable_const:IntervalIntegrable (fun _:ℝ=>(1:ℝ)) volume 0 1).1.mono_set Ioo_subset_Ioc_self
  apply C.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with z hz
  obtain ⟨A,B⟩:=excess_bounds ha hz
  rw [Real.norm_of_nonpos B]
  linarith
def finiteExcess(a:ℝ):ℝ:=∫z in (0:ℝ)..1,excess a z
theorem actual_bound {a:ℝ}(ha:1<a):-1≤finiteExcess a∧finiteExcess a≤0:=by
  unfold finiteExcess
  constructor
  · have H:=intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (intervalIntegrable_const:(IntervalIntegrable (fun _:ℝ=>(-1:ℝ)) volume 0 1)) (excess_interval ha)
      (fun z hz=>(excess_bounds ha hz).1)
    simpa using H
  · have H:=intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (excess_interval ha)
      (intervalIntegrable_const:(IntervalIntegrable (fun _:ℝ=>(0:ℝ)) volume 0 1))
      (fun z hz=>(excess_bounds ha hz).2)
    simpa using H
def renormLength(a:ℝ):ℝ:=a*width a-2*Real.log a+finiteExcess a
theorem cutoff_radial_log {a b:ℝ}(ha:1<a)(hb:b∈Ioo (0:ℝ) 1):
    2*Real.log (radius a b)=2*Real.log a-Real.log (1-b):=by
  unfold radius
  have A:0<a:=by linarith
  have B:0<1-b:=sub_pos.mpr hb.2
  rw [Real.log_div A.ne' (sqrt_pos.mpr B).ne',Real.log_sqrt B.le]
  ring
theorem actual_cutoff {a b:ℝ}(ha:1<a)(hb:b∈Ioo (0:ℝ) 1):
    (2*∫z in (0:ℝ)..b,lengthDensity a z)-2*Real.log (radius a b)=
       2*a*curve a b-2*Real.log a+∫z in (0:ℝ)..b,excess a z:=by
  have S:uIcc (0:ℝ) b⊆uIcc 0 1:=by
    rw [uIcc_of_le hb.1.le,uIcc_of_le (by norm_num:0≤(1:ℝ))]
    exact Icc_subset_Icc_right hb.2.le
  have I:IntervalIntegrable (slope a) volume 0 b:=(slope_interval ha).mono_set S
  have E:IntervalIntegrable (excess a) volume 0 b:=(excess_interval ha).mono_set S
  have C:ContinuousOn (fun z:ℝ=>1/(1-z)) (Icc 0 b):=by
    have T:Continuous (fun z:ℝ=>1-z):=continuous_const.sub continuous_id
    apply continuousOn_const.div T.continuousOn
    intro z hz;exact sub_ne_zero.mpr (hz.2.trans_lt hb.2).ne'
  have J:=C.intervalIntegrable_of_Icc (μ:=volume) hb.1.le
  have D:∫z in (0:ℝ)..b,1/(1-z)=-Real.log (1-b):=by
    have H(z:ℝ)(hz:z∈Icc 0 b):HasDerivAt (fun z:ℝ=>-Real.log (1-z)) (1/(1-z)) z:=by
      have P:1-z≠0:=sub_ne_zero.mpr (hz.2.trans_lt hb.2).ne'
      apply ((((Real.hasDerivAt_log P).scomp z ((hasDerivAt_id' z).const_sub 1))).neg).congr_deriv
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz=>H z (by simpa [uIcc_of_le hb.1.le] using hz)) J]
    norm_num
  rw [←intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr_Ioo_of_le hb.1.le
      (fun z hz=>actual_excess ha ⟨hz.1,hz.2.trans hb.2⟩)]
  rw [intervalIntegral.integral_add ((I.const_mul (2*a)).add J) E,
      intervalIntegral.integral_add (I.const_mul (2*a)) J,intervalIntegral.integral_const_mul,D,cutoff_radial_log ha hb]
  unfold curve
  ring
theorem actual_cutoff_limit {a:ℝ}(ha:1<a):
    Tendsto (fun b=>(2*∫z in (0:ℝ)..b,lengthDensity a z)-2*Real.log (radius a b))
      (𝓝[<] (1:ℝ)) (𝓝 (renormLength a)):=by
  have C (f:ℝ→ℝ)(h:IntervalIntegrable f volume 0 1):
      Tendsto (fun b=>∫z in (0:ℝ)..b,f z) (𝓝[<] (1:ℝ)) (𝓝 (∫z in (0:ℝ)..1,f z)):=by
    have I:IntegrableOn f (uIcc (0:ℝ) 1):=by
      rw [uIcc_of_le (by norm_num:0≤(1:ℝ)),integrableOn_Icc_iff_integrableOn_Ioc]
      exact h.1
    have P:=intervalIntegral.continuousOn_primitive_interval I 1 (by simp)
    apply P.tendsto.mono_left
    rw [uIcc_of_le (by norm_num:0≤(1:ℝ))]
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)),nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with b h H
    exact ⟨H.le,h.le⟩
  have H:=((C _ (slope_interval ha)).const_mul (2*a)).sub_const (2*Real.log a)
  have E:=H.add (C _ (excess_interval ha))
  unfold renormLength width curve finiteExcess
  rw [show a*(2*(∫z in (0:ℝ)..1,slope a z))=2*a*(∫z in (0:ℝ)..1,slope a z) by ring]
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)),nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with b h H
  exact (actual_cutoff ha ⟨H,h⟩).symm
theorem renorm_asymptotic:Tendsto (fun a=>renormLength a/width a) (𝓝[>] (1:ℝ)) (𝓝 1):=by
  have W:=width_diverges
  have I:Tendsto (fun a=>(width a)⁻¹) (𝓝[>] (1:ℝ)) (𝓝 0):=tendsto_inv_atTop_zero.comp W
  have logT:Tendsto Real.log (𝓝[>] (1:ℝ)) (𝓝 0):=by
    simpa using (Real.continuousAt_log (by norm_num: (1:ℝ)≠0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
  have B:Tendsto (fun a=>finiteExcess a*(width a)⁻¹) (𝓝[>] (1:ℝ)) (𝓝 0):=by
    have P:=I.norm
    simp only [norm_zero] at P
    apply squeeze_zero_norm' _ P
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ))] with a ha
    obtain ⟨A,B⟩:=actual_bound ha
    rw [norm_mul,Real.norm_of_nonpos B]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have H:=((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))).sub ((logT.const_mul 2).mul I)).add B
  simp only [mul_zero,sub_zero,add_zero] at H
  apply H.congr'
  filter_upwards [(tendsto_atTop.mp W 1)] with a ha
  unfold renormLength
  simp only [id_eq]
  field_simp [show width a≠0 by linarith] <;>ring
#print axioms actual_cutoff
#print axioms actual_cutoff_limit
#print axioms renorm_asymptotic
end AdS5CFT4.Gauge.HotPoint
