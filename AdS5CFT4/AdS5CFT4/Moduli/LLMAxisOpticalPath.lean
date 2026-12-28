import AdS5CFT4.Moduli.LLMAxisOpticalIntegral
/-! Real radial clock paths with the original LLM null tangent.
The finite-depth sequence and the infinite gray depth are compared
at the same macroscopic height; the endpoint y=0 is not assigned a
smooth extension for the gray source. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Optical
open Real Filter Set MeasureTheory
open scoped Topology Interval

def pathRate(N:ℕ):ℝ→ℝ:=(Ioi (0:ℝ)).piecewise (rayRate N) (fun _=>0)
def pathClock(N:ℕ)(y:ℝ):ℝ:=∫x in (0:ℝ)..y,pathRate N x

theorem pathRate_meas {N:ℕ}(Np:0<N):Measurable (pathRate N):=
  ContinuousOn.measurable_piecewise (fun y hy=>(ray_cont Np hy).continuousWithinAt)
    continuous_const.continuousOn measurableSet_Ioi

theorem actual_clock_jet {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    HasDerivAt (pathClock N) (rayRate N y) y:=by
  have J:IntervalIntegrable (pathRate N) volume 0 y:=by
    apply (ray_integrable Np le_rfl yp.le).congr
    rw [uIoc_of_le yp.le]
    intro x hx
    simp [pathRate,show x∈Ioi (0:ℝ) from hx.1]
  have E:pathRate N=ᶠ[𝓝 y] rayRate N:=by
    filter_upwards [eventually_gt_nhds yp] with x xp
    simp [pathRate,show x∈Ioi (0:ℝ) from xp]
  have C:ContinuousAt (pathRate N) y:=(ray_cont Np yp).congr_of_eventuallyEq E
  have d:=intervalIntegral.integral_hasDerivAt_right J
      (pathRate_meas Np).stronglyMeasurable.stronglyMeasurableAtFilter C
  rw [show pathRate N y=rayRate N y by simp [pathRate,show y∈Ioi (0:ℝ) from yp] ] at d
  exact d

theorem path_clock_depth {N:ℕ}(Np:0<N):
    pathClock N 1=opticalDepth N:=by
  unfold pathClock opticalDepth
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro y hy
  simp [pathRate,show y∈Ioi (0:ℝ) from hy.1]

theorem actual_clock_null {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y)(X Y:ℝ):
    0<deriv (pathClock N) y ∧
      Causal.shifted (hInv y (zfield (sharpDroplet N) 0 y)) X Y (deriv (pathClock N) y) 0 0 1 0=0:=by
  rw [(actual_clock_jet Np yp).deriv]
  exact actual_sharp_null Np yp X Y

theorem disk_finite_clock {s:ℝ}(sp:0<s)(b:ℝ)(bp:0<b):
    (∫y in (0:ℝ)..b,lightRate y (cap s y))=arctan (b/sqrt s):=by
  have E:(∫y in (0:ℝ)..b,lightRate y (cap s y))=(∫y in (0:ℝ)..b,sqrt s/(s+y^2)):=by
    apply intervalIntegral.integral_congr_Ioo_of_le bp.le
    intro y hy
    exact black_disk_rate sp hy.1
  rw [E]
  have p:=sqrt_pos.2 sp
  let f:ℝ→ℝ:=fun y=>arctan (y/sqrt s)
  have D:∀ y:ℝ,HasDerivAt f (sqrt s/(s+y^2)) y:=by
    intro y
    have J:=((hasDerivAt_id' y).div_const (sqrt s)).arctan
    apply J.congr_deriv
    field_simp [p.ne',show s+y^2≠0 by positivity]
    rw [sq_sqrt sp.le] <;>ring
  have C:Continuous (fun y:ℝ=>sqrt s/(s+y^2)):=by
    fun_prop (disch := intro; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>D y) (C.intervalIntegrable _ _)]
  simp [f]

def greyDelay(ε:ℝ):ℝ:=∫y in ε..1,greyRate y

theorem grey_actual_delay_lower {ε:ℝ}(ep:0<ε)(le:ε≤1):
    -log ε/3≤greyDelay ε:=by
  have C:ContinuousOn greyRate (Icc ε 1):=by
    intro y hy
    have yp:=ep.trans_le hy.1
    apply ContinuousAt.continuousWithinAt
    unfold greyRate lightRate cap
    fun_prop (disch := positivity)
  have M:ContinuousOn (fun y:ℝ=>1/(3*y)) (Icc ε 1):=by
    intro y hy
    have yp:=ep.trans_le hy.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have X:=intervalIntegral.integral_mono_on (μ:=volume) le (M.intervalIntegrable_of_Icc le)
    (C.intervalIntegrable_of_Icc le) (fun y hy=>grey_lower (ep.trans_le hy.1) hy.2)
  have E:(∫y in ε..1,1/(3*y))= -log ε/3:=by
    simp_rw [show ∀y:ℝ,1/(3*y)= (1/3)*y⁻¹ by intro y;ring]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ep zero_lt_one,log_div one_ne_zero ep.ne',
      log_one,zero_sub]
    ring
  rw [E] at X
  exact X

theorem grey_optical_diverges:Tendsto greyDelay (𝓝[>]0) atTop:=by
  have E:Tendsto (fun e:ℝ=> -log e/3) (𝓝[>]0) atTop:=by
    simpa [div_eq_mul_inv] using (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero).atTop_mul_const
      (show 0<(1/3:ℝ) by norm_num)
  rw [tendsto_atTop] at E ⊢
  intro b
  filter_upwards [E b,Ioo_mem_nhdsGT (by norm_num: (0:ℝ)<1)] with e h he
  exact h.trans (grey_actual_delay_lower he.1 he.2.le)

theorem sharp_optical_limit:Tendsto (fun N:ℕ=>opticalDepth N/log (N:ℝ)) atTop (𝓝 (1/4)):=by
  have l:Tendsto (fun N:ℕ=>log (N:ℝ)) atTop atTop:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have p:Tendsto (fun N:ℕ=>(3/8:ℝ)/log (N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop l
  have q:Tendsto (fun N:ℕ=>(1:ℝ)/log (N:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop l
  have A:=p.const_sub (1/4:ℝ)
  have B:=q.const_add (1/4:ℝ)
  simp only [sub_zero,add_zero] at A B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A B
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with N hp
    have h:0<log (N:ℝ):=log_pos (by exact_mod_cast hp)
    have E:1/4-(3/8:ℝ)/log (N:ℝ)=(log (N:ℝ)/4-3/8)/log (N:ℝ):=by field_simp [h.ne'] <;>ring
    rw [E]
    exact div_le_div_of_nonneg_right (sharp_log_bounds (zero_lt_one.trans hp)).1 h.le
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with N hp
    have h:0<log (N:ℝ):=log_pos (by exact_mod_cast hp)
    have E:1/4+1/log (N:ℝ)=(log (N:ℝ)/4+1)/log (N:ℝ):=by field_simp [h.ne'] <;>ring
    rw [E]
    exact div_le_div_of_nonneg_right (sharp_log_bounds (zero_lt_one.trans hp)).2 h.le

#print axioms actual_clock_null
#print axioms disk_finite_clock
#print axioms grey_optical_diverges
#print axioms sharp_optical_limit
end AdS5CFT4.Moduli.LLM.Optical
