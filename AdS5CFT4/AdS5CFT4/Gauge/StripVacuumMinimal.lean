import AdS5CFT4.Gauge.StripVacuumRenormalized
/-! A genuine calibration of arbitrary two-leg transverse-invariant
strip graphs, including a different turning depth. The bound is
integrated by actual endpoint work, not inferred from the Euler
equation. Its UV finite lower coefficient minimizes over every
positive depth at the true one-turn branch, when the total projected
width tends to the prescribed strip width. The unrestricted
non-invariant global RT classification remains separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set Filter MeasureTheory
open scoped Interval Topology
def baseKernel(t:ℝ):ℝ:=sqrt (1-t^6)/t^3
theorem base_split {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    baseKernel t=areaKernel t-slope t:=by
  unfold baseKernel areaKernel slope
  have A:=sq_sqrt (gap_pos ht).le
  field_simp [ht.1.ne',(sqrt_pos.mpr (gap_pos ht)).ne']
  nlinarith
theorem two_norm_lower {a b p:ℝ}(h:a^2+b^2=1):a*p+b≤sqrt (1+p^2):=by
  have A:0≤sqrt (1+p^2):=sqrt_nonneg _
  have B:(a*p+b)^2≤(sqrt (1+p^2))^2:=by
    rw [sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a-b*p),congrArg (fun x:ℝ=>x*p^2) h]
  by_cases H:0≤a*p+b
  · exact (sq_le_sq₀ H A).mp B
  · linarith
theorem graph_calibration {L s z:ℝ}(lp:0<L)(sp:0<s)(zp:0<z)(zs:z<s)(p:ℝ):
    L^3/s^3*p+L^3/z^3*sqrt (1-(z/s)^6)≤graphDensity L z p:=by
  let t:=z/s
  have ht:t∈Ioo (0:ℝ) 1:=⟨div_pos zp sp,(div_lt_one sp).mpr zs⟩
  have A:(t^3)^2+sqrt (1-t^6)^2=1:=by rw [sq_sqrt (gap_pos ht).le];ring
  have B:=mul_le_mul_of_nonneg_left (two_norm_lower (p:=p) A) (show 0≤L^3/z^3 by positivity)
  unfold graphDensity curveDensity
  rw [show p^2+(1:ℝ)^2=1+p^2 by ring]
  calc _=L^3/z^3*(t^3*p+sqrt (1-t^6)):=by unfold t;field_simp [zp.ne',sp.ne'] <;>ring
       _≤_:=B
def radialBase(L s z:ℝ):ℝ:=L^3/z^3*sqrt (1-(z/s)^6)
theorem radial_base_eq {L s z:ℝ}(sp:0<s)(zp:0<z):
    radialBase L s z=L^3/s^3*baseKernel (z/s):=by
  unfold radialBase baseKernel
  field_simp [sp.ne',zp.ne'] <;>ring
theorem base_integrable {ε s:ℝ}(ep:0<ε)(es:ε<s)(sp:0<s):
    IntervalIntegrable baseKernel volume (ε/s) 1:=by
  have H:ε/s∈Ioo (0:ℝ) 1:=⟨div_pos ep sp,(div_lt_one sp).mpr es⟩
  have P:=area_interval H.1 H.2.le
  have S:IntervalIntegrable slope volume (ε/s) 1:=slope_interval.mono_set (by
    rw [uIcc_of_le H.2.le,uIcc_of_le (by norm_num:(0:ℝ)≤1)]
    exact Icc_subset_Icc_left H.1.le)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le H.2.le,integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (((P.sub S).1).mono_set Ioo_subset_Ioc_self).congr_fun
    (fun t ht=>(base_split ⟨H.1.trans ht.1,ht.2⟩).symm) measurableSet_Ioo
theorem radial_base_integrable {L s ε:ℝ}(sp:0<s)(ep:0<ε)(es:ε<s):
    IntervalIntegrable (radialBase L s) volume ε s:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le es.le]
  have A:ContinuousOn (fun z:ℝ=>L^3/z^3) (Icc ε s):=
    continuousOn_const.div ((continuous_id.pow 3).continuousOn) (fun z hz=>show z^3≠0 from pow_ne_zero _ (ep.trans_le hz.1).ne')
  have B:Continuous (fun z:ℝ=>sqrt (1-(z/s)^6)):=by fun_prop
  exact A.mul B.continuousOn
theorem exact_base {L s ε:ℝ}(sp:0<s)(ep:0<ε)(es:ε<s):
    2*(∫z in ε..s,radialBase L s z)=cutArea L s ε-2*L^3/s^2*tail (ε/s):=by
  have H:ε/s∈Ioo (0:ℝ) 1:=⟨div_pos ep sp,(div_lt_one sp).mpr es⟩
  have E:(∫z in ε..s,radialBase L s z)=L^3/s^2*(∫t in ε/s..1,baseKernel t):=by
    calc _=∫z in ε..s,L^3/s^3*baseKernel (z/s):=by
           apply intervalIntegral.integral_congr
           intro z hz
           rw [uIcc_of_le es.le] at hz
           exact radial_base_eq sp (ep.trans_le hz.1)
         _=_:=by
           rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div baseKernel sp.ne',div_self sp.ne',smul_eq_mul]
           field_simp [sp.ne'] <;>ring
  have P:=area_interval H.1 H.2.le
  have S:IntervalIntegrable slope volume (ε/s) 1:=slope_interval.mono_set (by
    rw [uIcc_of_le H.2.le,uIcc_of_le (by norm_num:(0:ℝ)≤1)]
    exact Icc_subset_Icc_left H.1.le)
  have K:(∫t in ε/s..1,baseKernel t)=(∫t in ε/s..1,areaKernel t)-(∫t in ε/s..1,slope t):=by
    rw [intervalIntegral.integral_congr_Ioo_of_le H.2.le (fun t ht=>base_split ⟨H.1.trans ht.1,ht.2⟩),
      intervalIntegral.integral_sub P S]
  rw [E,K,cutArea,tail]
  ring
theorem leg_bound {L s ε:ℝ}(lp:0<L)(sp:0<s)(ep:0<ε)(es:ε<s)
    {X D:ℝ→ℝ}(C:ContinuousOn X (Icc ε s))(H:∀z∈Ioo ε s,HasDerivAt X (D z) z)
    (I:IntervalIntegrable D volume ε s)(A:IntervalIntegrable (fun z=>graphDensity L z (D z)) volume ε s):
    L^3/s^3*(X s-X ε)+(∫z in ε..s,radialBase L s z)≤∫z in ε..s,graphDensity L z (D z):=by
  have M:=intervalIntegral.integral_mono_on_of_le_Ioo es.le ((I.const_mul _).add (radial_base_integrable sp ep es)) A
    (fun z hz=>graph_calibration lp sp (ep.trans hz.1) hz.2 (D z))
  rw [intervalIntegral.integral_add (I.const_mul _) (radial_base_integrable sp ep es),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le es.le C H I] at M
  exact M
def depthBound (L w s:ℝ):ℝ:=L^3*(w/s^3-3*widthConst/s^2)
theorem base_finite_limit {L s:ℝ}(lp:0<L)(sp:0<s):
    Tendsto (fun ε=>2*(∫z in ε..s,radialBase L s z)-L^3/ε^2) (𝓝[>] (0:ℝ))
      (𝓝 (-3*L^3*widthConst/s^2)):=by
  have A:=(finite_area_limit lp sp).sub ((tail_zero.comp (t_to_zero sp)).const_mul (2*L^3/s^2))
  have E:finiteArea L s-2*L^3/s^2*widthConst= -3*L^3*widthConst/s^2:=by unfold finiteArea;ring
  rw [E] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds sp)] with ε ep es
  simp only [Function.comp_apply]
  rw [exact_base sp ep es,renArea]
  ring
theorem global_depth_lower {L w s:ℝ}(lp:0<L)(wp:0<w)(sp:0<s):
    -4*L^3*widthConst^3/w^2≤depthBound L w s:=by
  let x:=w/(2*widthConst*s)
  have X:0<x:=by unfold x;positivity [width_positive]
  have A:0≤(x-1)^2*(2*x+1):=by positivity
  have B:depthBound L w s+4*L^3*widthConst^3/w^2=
      4*L^3*widthConst^3/w^2*((x-1)^2*(2*x+1)):=by
    unfold depthBound x
    field_simp [wp.ne',sp.ne',width_positive.ne'] <;>ring
  have N:0≤depthBound L w s+4*L^3*widthConst^3/w^2:=by
    rw [B];exact mul_nonneg (by positivity [width_positive]) A
  apply sub_nonneg.mp
  convert N using 1 <;>ring
#print axioms graph_calibration
#print axioms leg_bound
#print axioms base_finite_limit
#print axioms global_depth_lower
end AdS5CFT4.Gauge.StripVacuum
