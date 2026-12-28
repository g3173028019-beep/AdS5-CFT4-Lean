import AdS5CFT4.Gauge.HYSecondSources
/-! # Reconstructed regular metric response from actual tensor sources
A true quadrature, with UV data fixed and no introduced integration
constant at the horizon, produces each second-order radial tensor.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity
open Real Set Filter MeasureTheory Row
open scoped Topology
def grad (i:Row) (t:ℝ):=(ct i*t+t^3*residual i t)/(1-t^4)
def metricC (i:Row) (t:ℝ):=∫s in (0:ℝ)..t,grad i s
def metric (i:Row) (r:ℝ):=metricC i (1/r)
theorem grad_zero (i:Row):Tendsto (grad i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have t:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  unfold grad
  have a:=((t.const_mul (ct i)).add ((t.pow 3).mul (residual_limit i))).div (((t.pow 4).const_sub 1)) (by norm_num)
  change Tendsto (fun t:ℝ=>(ct i*t+t^3*residual i t)/(1-t^4)) _ _ at a
  simpa using a
private theorem residual_cont (i:Row) {t:ℝ} (h:0<t):ContinuousAt (residual i) t:=by
  have A:ContinuousAt A0 t:=(A0_d h.le).continuousAt
  have B:ContinuousAt Fc t:=(Fc_d h.le).continuousAt
  cases i <;>unfold residual res0 <;>fun_prop (disch:=positivity)
theorem grad_cont (i:Row) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):ContinuousAt (grad i) t:=by
  have v:=residual_cont i h.1
  have n:1-t^4≠0:=sub_ne_zero.mpr (pow_lt_one₀ h.1.le h.2 (by decide)).ne'
  unfold grad;fun_prop (disch:=exact n)
theorem grad_on (i:Row) {b:ℝ} (B:0<b) (h:b<1):ContinuousOn (grad i) (Icc 0 b):=by
  intro x hx
  rcases hx.1.eq_or_lt with e|p
  · subst x
    have c:ContinuousWithinAt (grad i) (Ici 0) 0:=by
      have eq:Ici (0:ℝ)=insert 0 (Ioi 0):=by ext x;simp only [mem_insert_iff,mem_Ici,mem_Ioi];exact ⟨fun h=>h.eq_or_lt.imp Eq.symm id,fun h=>h.elim (fun e=>e.ge) le_of_lt⟩
      rw [eq,continuousWithinAt_insert_self];change Tendsto _ _ (𝓝 (grad i 0))
      simpa [grad] using grad_zero i
    exact c.mono Icc_subset_Ici_self
  · exact (grad_cont i ⟨p,hx.2.trans_lt h⟩).continuousWithinAt
theorem cgrad (i:Row) {t:ℝ} (h:t∈Ioo (0:ℝ) 1):HasDerivAt (metricC i) (grad i t) t:=by
  have c:=grad_cont i h
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (grad_on i h.1 h.2).intervalIntegrable_of_Icc h.1.le
  · exact ContinuousAt.stronglyMeasurableAtFilter (μ:=volume) isOpen_Ioo (fun x hx=>grad_cont i hx) t h
  · exact c
theorem metric_uv (i:Row):Tendsto (metricC i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  let b:ℝ:=1/2
  have G:ContinuousOn (grad i) (Icc 0 b):=grad_on i (by norm_num [b]) (by norm_num [b])
  have I:IntervalIntegrable (grad i) volume 0 b:=G.intervalIntegrable_of_Icc (by norm_num [b]:0≤b)
  have C:ContinuousOn (metricC i) (Icc 0 b):=by
    unfold metricC
    simpa only [uIcc_of_le (by norm_num [b]:0≤b)] using (intervalIntegral.continuousOn_primitive_interval' I left_mem_uIcc)
  have c:ContinuousWithinAt (metricC i) (Icc 0 b) 0:=C 0 (by norm_num [b])
  have sub:Icc (0:ℝ) b∈𝓝[>] 0:=by filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num [b]:0<b))] with x hx hy;exact ⟨hx.le,hy.le⟩
  have E:Tendsto (metricC i) (𝓝[>] 0) (𝓝 (metricC i 0)):=c.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr sub))
  simpa [metricC] using E
theorem coefficient (i:Row):Tendsto (fun t:ℝ=>(metricC i t-ct i*t^2/2)/t^4) (𝓝[>] 0) (𝓝 (transport i/4)):=by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun t=>grad i t-ct i*t) (g':=fun t=>4*t^3)
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with t hp hi
    apply ((cgrad i ⟨hp,hi⟩).sub (((hasDerivAt_pow 2 t).const_mul (ct i)).div_const 2)).congr_deriv
    ring
  · filter_upwards with t;simpa using hasDerivAt_pow 4 t
  · filter_upwards [self_mem_nhdsWithin] with t (h:0<t);positivity
  · have t:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (metric_uv i).sub (((t.pow 2).const_mul (ct i)).div_const 2)
  · have t:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using t.pow 4
  · have t:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    have v:=((residual_limit i).add ((t.pow 2).const_mul (ct i))).div (((t.pow 4).const_sub 1).const_mul 4) (by norm_num)
    simp only [zero_pow (by decide:2≠0),zero_pow (by decide:4≠0),mul_zero,add_zero,sub_zero,mul_one] at v
    apply v.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with t (ht:0<t) hl
    change (residual i t+ct i*t^2)/(4*(1-t^4))=(grad i t-ct i*t)/(4*t^3)
    have nz:1-t^4≠0:=sub_ne_zero.mpr (pow_lt_one₀ ht.le hl (n:=4) (by decide)).ne'
    unfold grad;field_simp [ht.ne',nz] <;>ring
theorem radial_d (i:Row) {r:ℝ} (h:1<r):HasDerivAt (metric i) (-grad i (1/r)/r^2) r:=by
  have hr:0<r:=zero_lt_one.trans h
  have d:HasDerivAt (fun x:ℝ=>1/x) (-1/r^2) r:=by
    apply ((hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id r) hr.ne').congr_deriv;simp [id_eq] <;>ring
  apply ((cgrad i ⟨one_div_pos.mpr hr,(div_lt_one hr).mpr h⟩).comp r d).congr_deriv
  ring
theorem radial_flux (i:Row) {r:ℝ} (h:1<r): -w r*deriv (metric i) r=primitive i r:=by
  have hr:0<r:=zero_lt_one.trans h
  rw [(radial_d i h).deriv];unfold grad w
  rw [residual_exact i (one_div_pos.mpr hr)]
  have n:r^4-1≠0:=sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ h (n:=4) (by decide)))
  simp only [one_div_div];field_simp [hr.ne',n];ring
theorem radial_equation (i:Row) {r:ℝ} (h:1<r):HasDerivAt (fun r=> -w r*deriv (metric i) r) (J i r) r:=by
  apply (primitive_d i (zero_lt_one.trans h)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with u hu;exact (radial_flux i hu)
#print axioms coefficient
#print axioms radial_equation
end AdS5CFT4.Gauge.FluidGravity

