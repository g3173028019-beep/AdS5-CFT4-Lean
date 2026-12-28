import AdS5CFT4.Gauge.STULongUVEven
import AdS5CFT4.Gauge.FuchsTaylorPrimitive
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Filter Set
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem analytic_even_divided_twice{f:ℝ→E}(A:AnalyticAt ℝ f 0)(Even:∀t:ℝ,f (-t)=f t):
    ∃D:ℝ→E,AnalyticAt ℝ D 0∧∃δ>0,∀t:ℝ,‖t‖<δ→f t=f 0+t^2 • D t:=by
  have J:=A.differentiableAt.hasDerivAt
  have N:=J.scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).neg) (by simp)
  have Jn:HasDerivAt f (-deriv f 0) 0:=by simpa [Function.comp_def,Even] using N
  have E0:=J.unique Jn
  have H:deriv f 0+deriv f 0=0:=(congrArg (fun z:E=>z+deriv f 0) E0).trans (neg_add_cancel _)
  have Z:deriv f 0=0:=by
    have T:(2:ℝ) • deriv f 0=0:=by rw [two_smul];exact H
    exact (smul_eq_zero.mp T).resolve_left (by norm_num)
  obtain ⟨B,BA,δ,dp,BE⟩:=analytic_divided_difference A
  have BJ:HasDerivAt (fun t:ℝ=>f 0+t • B t) (B 0) 0:=by
    have V:=(hasDerivAt_id' (0:ℝ)).smul BA.differentiableAt.hasDerivAt
    have EQ:((fun x:ℝ=>x) • B)=(fun t:ℝ=>t • B t):=by funext t;simp only [Pi.smul_apply']
    rw [EQ] at V
    have W:HasDerivAt (fun t:ℝ=>t • B t) (B 0) 0:=by simpa only [zero_smul,one_smul,zero_add] using V
    exact W.const_add (f 0)
  have EQ:f=ᶠ[𝓝 0] (fun t=>f 0+t • B t):=by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) dp] with t T
    have T':‖t‖<δ:=by simpa [Metric.mem_ball,dist_zero_right] using T
    simpa only [zero_add] using BE t T'
  have B0:B 0=0:=((BJ.congr_of_eventuallyEq EQ).unique J).trans Z
  obtain ⟨D,DA,ρ,rp,DE⟩:=analytic_divided_difference BA
  refine ⟨D,DA,min δ ρ,lt_min dp rp,?_⟩
  intro t T
  have H0:f t=f 0+t • B t:=by simpa only [zero_add] using BE t (T.trans_le (min_le_left ..))
  have H1:B t=B 0+t • D t:=by simpa only [zero_add] using DE t (T.trans_le (min_le_right ..))
  rw [H0,H1,B0,zero_add,smul_smul,pow_two]
#print axioms analytic_even_divided_twice
end AdS5CFT4.Gauge.FuchsTaylor
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.FuchsTaylor
theorem actual_uv_second_remainder(Q:Charge)(h:ℝ){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):
    ∃D:ℝ→(State15→L[ℂ]State15),AnalyticAt ℝ D 0∧∃δ>0,∀t:ℝ,‖t‖<δ→
      uvRankOperator Q h s (k:ℂ) t=uvRankOperator Q h s (k:ℂ) 0+t^2 • D t:=
  analytic_even_divided_twice (uv_operator_analytic Q h hs hk) (actual_uv_operator_even Q h s (k:ℂ))
#print axioms actual_uv_second_remainder
end AdS5CFT4.Gauge.STULongDual
