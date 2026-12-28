import AdS5CFT4.Gauge.BlackVolumeIntegrable
/-! True late-time divergence at the interior double root.
The EF time integral is ordinary and finite for every b>1/2.
Its boundary static clock is fixed by assigning t=0 at the
interior reflection point, with the real tortoise continuation;
no principal-value horizon singularity is integrated. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackVolume
open Real Set MeasureTheory Filter
open AdS5CFT4.Gauge.Chaos (tortoise)
open scoped Interval Topology
theorem mom_le_half {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):mom b≤1/2:=by
  have A:=max_momSq b
  have P:0<mom b:=mom_pos hb
  nlinarith [sq_nonneg (mom b-1/2)]
theorem rad_cube_lower {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):
    1/2≤rad b x^3:=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1])
  by_cases H:1≤rad b x
  · have Q:1≤rad b x^3:=by simpa using pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) H 3
    linarith
  · have Q:rad b x^4≤rad b x^3:=by
      rw [show rad b x^4=rad b x^3*rad b x by ring]
      exact mul_le_of_le_one_right (pow_nonneg A.le _) (le_of_lt (not_le.mp H))
    rw [rad_pow4 (by linarith [hb.1])] at Q
    linarith [hb.1]
theorem near_critical_lower {b δ:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(d0:0<δ)(d1:δ<1)
    (small:2*b-1≤δ): -Real.log δ/24≤timeTotal b:=by
  have Inv:ContinuousOn (fun z:ℝ=>z⁻¹) (Icc δ 1):=by
    apply continuousOn_id.inv₀
    intro z hz
    exact (d0.trans_le hz.1).ne'
  have K:IntervalIntegrable (fun z:ℝ=>(1/24:ℝ)*z⁻¹) volume δ 1:=
    (Inv.const_mul _).intervalIntegrable_of_Icc d1.le
  have I:IntervalIntegrable (timeKernel b) volume δ 1:=intervalIntegrable_iff_integrableOn_Ioc_of_le d1.le |>.2
    ((all_time_integrable hb).mono_set (fun x hx=>d0.trans hx.1))
  have B(x:ℝ)(hx:x∈Ioo δ 1):(1/24:ℝ)*x⁻¹≤timeKernel b x:=by
    have X:0<x:=d0.trans hx.1
    have P:=mom_pos hb
    have S:0<sqrt (discr b x):=sqrt_pos.mpr (discr_pos hb X)
    have T:discr b x≤2*x^2:=by unfold discr;nlinarith [mul_le_mul_of_nonneg_left (small.trans hx.1.le) X.le]
    have D:=sqrt_le_sqrt T
    rw [sqrt_mul (by norm_num:0≤(2:ℝ)),sqrt_sq X.le] at D
    have Q:sqrt (2:ℝ)≤3/2:=by nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),sqrt_nonneg (2:ℝ)]
    have D0:sqrt (discr b x)≤3/2*x:=D.trans (mul_le_mul_of_nonneg_right Q X.le)
    have D1:sqrt (discr b x)+mom b≤2:=by linarith [mom_le_half hb,hx.2]
    unfold timeKernel
    calc
      _=(1/2)/(12*x):=by field_simp [X.ne'];ring
      _≤(1/2)/(4*sqrt (discr b x)*(sqrt (discr b x)+mom b)):=by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right D1 S.le,mul_le_mul_of_nonneg_right D0 (by norm_num:0≤(8:ℝ))]
      _≤_:=div_le_div_of_nonneg_right (rad_cube_lower hb X) (by positivity)
  have L:=intervalIntegral.integral_mono_on_of_le_Ioo d1.le K I B
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos d0 (by norm_num),show 1/δ=δ⁻¹ by rw [one_div],Real.log_inv] at L
  have M:(∫x in Ioc δ 1,timeKernel b x)≤timeTotal b:=by
    unfold timeTotal
    apply setIntegral_mono_set (all_time_integrable hb)
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      exact (time_positive hb hx).le
    · exact Eventually.of_forall (fun x hx=>d0.trans hx.1)
  rw [←intervalIntegral.integral_of_le d1.le] at M
  linarith
theorem actual_time_diverges:Tendsto timeTotal (𝓝[>] (1/2:ℝ)) atTop:=by
  apply tendsto_atTop.mpr
  intro M
  let δ:=Real.exp (-24*(max M 0+1))
  have d0:0<δ:=exp_pos _
  have d1:δ<1:=by
    unfold δ;rw [exp_lt_one_iff]
    nlinarith [le_max_right M 0]
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (1/2:ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (1/2:ℝ)<1 by norm_num)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (1/2:ℝ)<(δ+1)/2 by linarith))] with b h h1 hδ
  have hD:b<(δ+1)/2:=hδ
  have W:=near_critical_lower ⟨h,h1⟩ d0 d1 (by linarith)
  unfold δ at W
  rw [Real.log_exp] at W
  linarith [le_max_left M 0]
def clockShift(b:ℝ):ℝ:=tortoise (rad b 0)-π/4
def boundaryTime(b:ℝ):ℝ:=timeTotal b+clockShift b
def finiteClock(b x:ℝ):ℝ:=timeCurve b x+tortoise (rad b 0)-tortoise (rad b x)
theorem tortoise_infinity:Tendsto tortoise atTop (𝓝 (π/4)):=by
  have A:Tendsto (fun r:ℝ=>2/(r+1)) atTop (𝓝 0):=by
    have B:Tendsto (fun r:ℝ=>r+1) atTop atTop:=by simpa using tendsto_atTop_add_const_right atTop 1 tendsto_id
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp B).const_mul 2
  have B:=A.const_sub 1
  simp only [sub_zero] at B
  have C:Tendsto (fun r:ℝ=>(r-1)/(r+1)) atTop (𝓝 1):=by
    apply B.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    field_simp [show r+1≠0 by linarith] <;>ring
  have E:=((Real.continuousAt_log (by norm_num:(1:ℝ)≠0)).tendsto.comp C).div_const 4
  have K:=(Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const (2:ℝ)
  have H:=E.add K
  norm_num [Function.comp_def] at H
  rw [show π/2/2=π/4 by ring] at H
  exact H
theorem rad_atTop(b:ℝ):Tendsto (rad b) atTop atTop:=by
  have A:Tendsto (fun x:ℝ=>b+x) atTop atTop:=by simpa using tendsto_atTop_add_const_left atTop b tendsto_id
  exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp A)
theorem actual_boundary_clock {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    Tendsto (finiteClock b) atTop (𝓝 (boundaryTime b)):=by
  have A:=(actual_time_limit hb).add_const (tortoise (rad b 0))
  have B:=tortoise_infinity.comp (rad_atTop b)
  have H:=A.sub B
  have Q:timeTotal b+tortoise (rad b 0)-π/4=boundaryTime b:=by unfold boundaryTime clockShift;ring
  rw [←Q]
  exact H
theorem tortoise_cont {r:ℝ}(hr:0<r)(h:r≠1):ContinuousAt tortoise r:=by
  have H:(r-1)/(r+1)≠0:=div_ne_zero (sub_ne_zero.mpr h) (by linarith)
  have A:Continuous (fun x:ℝ=>x-1):=continuous_id.sub continuous_const
  have B:Continuous (fun x:ℝ=>x+1):=continuous_id.add continuous_const
  have C:ContinuousAt (fun x:ℝ=>(x-1)/(x+1)) r:=A.continuousAt.div B.continuousAt (by linarith)
  have D:ContinuousAt (fun x:ℝ=>Real.log ((x-1)/(x+1))) r:=
    ContinuousAt.comp (f:=fun x:ℝ=>(x-1)/(x+1)) (Real.continuousAt_log H) C
  unfold tortoise
  exact (D.div_const 4).add (Real.continuous_arctan.continuousAt.div_const 2)
theorem shift_cont:ContinuousAt clockShift (1/2:ℝ):=by
  have A:0<rad (1/2) 0:=rad_pos (by norm_num)
  have B:rad (1/2) 0<1:=by
    by_contra H
    have Q:1≤rad (1/2) 0^4:=by simpa using pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) (not_lt.mp H) 4
    rw [rad_pow4 (by norm_num)] at Q
    norm_num at Q
  have E:ContinuousAt (fun b=>rad b 0) (1/2:ℝ):=by unfold rad;fun_prop
  unfold clockShift
  exact (ContinuousAt.comp (f:=fun b:ℝ=>rad b 0) (tortoise_cont A B.ne) E).sub continuousAt_const
theorem boundary_time_diverges:Tendsto boundaryTime (𝓝[>] (1/2:ℝ)) atTop:=
  actual_time_diverges.atTop_add (shift_cont.tendsto.mono_left nhdsWithin_le_nhds)
#print axioms actual_time_diverges
#print axioms actual_boundary_clock
#print axioms boundary_time_diverges
end AdS5CFT4.Gauge.BlackVolume
