import AdS5CFT4.Gauge.SphereShapeLogDensity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Actual renormalized cutoff window and its logarithmic scale
change. A Cauchy mean value theorem on the genuine radial integral
proves the coefficient at fixed ratio Q>1 as ε→0; no unjustified
termwise integration of a formal asymptotic series. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Filter Set MeasureTheory
open scoped Topology
def primitive(f:ℝ→ℝ)(z:ℝ):ℝ:=∫s in (1/2:ℝ)..z,f s
lemma radial_interval_integrable {f:ℝ→ℝ}(C:ContinuousOn f (Ioo (0:ℝ) 1))
    {s t:ℝ}(S:0<s)(S1:s<1)(T:0<t)(T1:t<1):
    IntervalIntegrable f volume s t:=by
  apply (C.mono ?_).intervalIntegrable
  intro x hx
  exact ⟨(lt_min S T).trans_le hx.1,hx.2.trans_lt (max_lt S1 T1)⟩
lemma primitive_jet {f:ℝ→ℝ}(C:ContinuousOn f (Ioo (0:ℝ) 1))
    {z:ℝ}(hz:0<z)(ht:z<1):HasDerivAt (primitive f) (f z) z:=
  intervalIntegral.integral_hasDerivAt_right (radial_interval_integrable C (by norm_num) (by norm_num) hz ht)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo C z ⟨hz,ht⟩)
    (C.continuousAt (Ioo_mem_nhds hz ht))
lemma physical_log_step {f:ℝ→ℝ}(C:ContinuousOn f (Ioo (0:ℝ) 1))
    {s t:ℝ}(S:0<s)(T:t<1)(ST:s<t):
    ∃c∈Icc s t,(∫x in s..t,f x)=(log t-log s)*(c*f c):=by
  obtain ⟨c,hc,E⟩:=exists_ratio_hasDerivAt_eq_ratio_slope
      (primitive f) f ST (fun x hx=>(primitive_jet C (S.trans_le hx.1) (hx.2.trans_lt T)).continuousAt.continuousWithinAt)
      (fun x hx=>primitive_jet C (S.trans hx.1) (hx.2.trans T))
      log (fun x=>1/x)
      (fun x hx=>(continuousAt_log (S.trans_le hx.1).ne').continuousWithinAt)
      (fun x hx=>by simpa [one_div] using hasDerivAt_log (S.trans hx.1).ne')
  have J:primitive f t-primitive f s=(∫x in s..t,f x):=by
    unfold primitive
    have K:=intervalIntegral.integral_add_adjacent_intervals
      (radial_interval_integrable C (s:=(1/2:ℝ)) (t:=s) (by norm_num) (by norm_num) S (ST.trans T))
      (radial_interval_integrable C S (ST.trans T) (S.trans ST) T)
    linarith
  refine ⟨c,Ioo_subset_Icc_self hc,?_⟩
  rw [←J]
  field_simp [(S.trans hc.1).ne'] at E
  linear_combination -E

theorem actual_log_window {f:ℝ→ℝ}{K Q:ℝ}(C:ContinuousOn f (Ioo (0:ℝ) 1))
    (hq:1<Q)(L:Tendsto (fun z=>z*f z) (𝓝[>] 0) (𝓝 K)):
    Tendsto (fun ε=>∫z in ε..Q*ε,f z) (𝓝[>] (0:ℝ)) (𝓝 (log Q*K)):=by
  let c(s:ℝ):ℝ:=if H:0<s ∧ Q*s<1 then
      Classical.choose (physical_log_step C H.1 H.2 (by nlinarith [mul_pos (sub_pos.mpr hq) H.1])) else 0
  have use {s:ℝ}(H:0<s ∧ Q*s<1):c s∈Icc s (Q*s) ∧
      (∫x in s..Q*s,f x)=log Q*(c s*f (c s)):=by
    have E:=Classical.choose_spec (physical_log_step C H.1 H.2
      (show s<Q*s from by nlinarith [mul_pos (sub_pos.mpr hq) H.1]))
    dsimp only [c]
    rw [dif_pos H]
    refine ⟨E.1,?_⟩
    calc
      _=(log (Q*s)-log s)*(Classical.choose (physical_log_step C H.1 H.2
        (show s<Q*s from by nlinarith [mul_pos (sub_pos.mpr hq) H.1]))*
        f (Classical.choose (physical_log_step C H.1 H.2
        (show s<Q*s from by nlinarith [mul_pos (sub_pos.mpr hq) H.1])))):=E.2
      _=_:=congrArg (fun u=>u*_) (by rw [log_mul (zero_lt_one.trans hq).ne' H.1.ne',add_sub_cancel_right])
  have J:∀ᶠ s:ℝ in 𝓝[>] 0,0<s ∧ Q*s<1:=by
    have U:Tendsto (fun s:ℝ=>Q*s) (𝓝[>] 0) (𝓝 0):=by simpa using z_zero.const_mul Q
    have T:=U.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),T] with s hs ht
    exact ⟨hs,by simpa using ht⟩
  have P:∀ᶠs:ℝ in 𝓝[>] 0,0<c s:=by
    filter_upwards [J] with s hs
    exact hs.1.trans_le (use hs).1.1
  have B:Tendsto c (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨squeeze_zero' (P.mono fun _ hs=>hs.le) ?_ (by simpa using z_zero.const_mul Q),P⟩
    filter_upwards [J] with s hs
    exact (use hs).1.2
  have T:=(L.comp B).const_mul (log Q)
  apply T.congr'
  filter_upwards [J] with s hs
  exact (use hs).2.symm

theorem actual_sphere_log {a Q:ℝ}(ha:1/2≤a)(hq:1<Q):
    Tendsto (fun ε=>∫z in ε..Q*ε,rawSub a z) (𝓝[>] (0:ℝ))
      (𝓝 (-(eigenvalue a*(eigenvalue a-2))/4*log Q)):=by
  convert actual_log_window (rawSub_cont ha) hq (true_raw_log_density ha) using 1
  ring

#print axioms physical_log_step
#print axioms actual_sphere_log
end AdS5CFT4.Gauge.SphereShape
