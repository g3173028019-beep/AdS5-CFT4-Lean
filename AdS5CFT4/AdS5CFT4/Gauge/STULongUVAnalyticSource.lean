import AdS5CFT4.Gauge.STULongUVPhysicalOperator
import AdS5CFT4.Gauge.STULongFuchsAnalyticSource
/-! Analyticity of the complete physical inverse-radius source,
not merely its leading indicial approximation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
theorem uv_hat_q_analytic{J:ℝ→HorCoeff}(H:HorAnalytic J 0)(nc:(J 0).C≠0)(F:FourierFields)(i:N):
    AnalyticAt ℝ (fun t=>uvHatQForce (J t) (t:ℂ) F i) 0:=by
  have Y:=H.Y0 i;have C:=H.C;have Q:=H.q i
  have T:=real_analytic_complex (show AnalyticAt ℝ (fun t:ℝ=>t) 0 from analyticAt_id)
  unfold uvHatQForce;fun_prop (disch:=assumption)
theorem uv_hat_u_analytic{J:ℝ→HorCoeff}(H:HorAnalytic J 0)(F:FourierFields)(i:N):
    AnalyticAt ℝ (fun t=>uvUForce (J t) F i) 0:=by
  have U:=H.U0 i
  unfold uvUForce;fun_prop
theorem uv_hat_source_analytic{J:ℝ→HorCoeff}(H:HorAnalytic J 0)(na:(J 0).A≠0)(nc:(J 0).C≠0)
    {AH GH:ℝ→ℂ}(A0:AnalyticAt ℝ AH 0)(G0:AnalyticAt ℝ GH 0)(F:FourierFields):
    let S:=fun t=>uvHatSource (J t) (AH t) (GH t) (t:ℂ) F
    AnalyticAt ℝ (fun t=>(S t).u) 0∧AnalyticAt ℝ (fun t=>(S t).v) 0∧AnalyticAt ℝ (fun t=>(S t).w) 0:=by
  dsimp only
  have AC:=mul_ne_zero na nc
  have A:=H.A;have C:=H.C;have D:=H.D;have B:=H.Bp
  have Xp(i:N):=H.xp i
  have Y(i:N):=H.Y0 i
  have Q(i:N):=H.q i
  have U(i:N):=uv_hat_u_analytic H F i
  have E(i:N):=uv_hat_q_analytic H nc F i
  have T:=real_analytic_complex (show AnalyticAt ℝ (fun t:ℝ=>t) 0 from analyticAt_id)
  have U0:AnalyticAt ℝ (fun t=>∑i:N,uvUForce (J t) F i) 0:=Finset.analyticAt_fun_sum _ (fun i _=>U i)
  have E0:AnalyticAt ℝ (fun t=>∑i:N,uvHatQForce (J t) (t:ℂ) F i) 0:=Finset.analyticAt_fun_sum _ (fun i _=>E i)
  refine ⟨?_,?_,?_⟩ <;>simp only [uvHatSource] <;>fun_prop (disch:=assumption)
theorem uv_hat_metric_analytic{J:ℝ→HorCoeff}(H:HorAnalytic J 0)(na:(J 0).A≠0)(nc:(J 0).C≠0)
    {AH GH:ℝ→ℂ}(A0:AnalyticAt ℝ AH 0)(G0:AnalyticAt ℝ GH 0)(s k:ℂ)
    (nd:horDet (J 0) s (Complex.I*k)≠0)(a:State15):
    let d:=fun t=>uvHatMetric (J t) (AH t) (GH t) (t:ℂ) s k a
    AnalyticAt ℝ (fun t=>(d t).u) 0∧AnalyticAt ℝ (fun t=>(d t).v) 0∧AnalyticAt ℝ (fun t=>(d t).w) 0:=by
  have A:=H.A;have C:=H.C;have α:=H.α;have γ:=H.γ
  have D:=hor_det_analytic H na nc s (Complex.I*k)
  obtain ⟨U,V,W⟩:=uv_hat_source_analytic H na nc A0 G0 (stateFields s k a)
  dsimp only
  refine ⟨?_,?_,?_⟩ <;>simp only [uvHatMetric,horSolve] <;>fun_prop (disch:=assumption)
theorem uv_hat_acc_analytic{J:ℝ→HorCoeff}(H:HorAnalytic J 0)(na:(J 0).A≠0)(nc:(J 0).C≠0)
    {AH GH:ℝ→ℂ}(A0:AnalyticAt ℝ AH 0)(G0:AnalyticAt ℝ GH 0)(s k:ℂ)
    (nd:horDet (J 0) s (Complex.I*k)≠0)(a:State15):
    let F:=stateFields s k a
    let d:=fun t=>uvHatMetric (J t) (AH t) (GH t) (t:ℂ) s k a
    AnalyticAt ℝ (fun t=>uvHatBAccel (J t) (t:ℂ) F (d t)) 0∧
    (∀i:N,AnalyticAt ℝ (fun t=>uvHatXAccel (J t) (t:ℂ) F (d t) i) 0)∧
    ∀i:N,AnalyticAt ℝ (fun t=>uvHatQAccel (J t) (t:ℂ) F i) 0:=by
  dsimp only
  have AC:=mul_ne_zero na nc
  have A:=H.A;have C:=H.C;have D:=H.D;have B:=H.Bp;have E:=H.ell
  have X(i:N):=H.xp i
  have Q(i:N):=H.q i
  have L(i:N):=H.ellq i
  have U0(i:N):=uv_hat_u_analytic H (stateFields s k a) i
  have Q0(i:N):=uv_hat_q_analytic H nc (stateFields s k a) i
  have T:=real_analytic_complex (show AnalyticAt ℝ (fun t:ℝ=>t) 0 from analyticAt_id)
  obtain ⟨DU,DV,DW⟩:=uv_hat_metric_analytic H na nc A0 G0 s k nd a
  refine ⟨?_,?_,?_⟩
  · unfold uvHatBAccel uvHatBForce uvFreq
    fun_prop (disch:=assumption)
  · intro i
    unfold uvHatXAccel uvHatXForce uvFreq projectC
    fun_prop (disch:=assumption)
  · intro i
    unfold uvHatQAccel uvFreq
    fun_prop (disch:=assumption)
theorem uv_hat_rhs_analytic{J:ℝ→HorCoeff}(H:HorAnalytic J 0)(na:(J 0).A≠0)(nc:(J 0).C≠0)
    {AH GH:ℝ→ℂ}(A0:AnalyticAt ℝ AH 0)(G0:AnalyticAt ℝ GH 0)(s k:ℂ)
    (nd:horDet (J 0) s (Complex.I*k)≠0)(a:State15):
    AnalyticAt ℝ (fun t=>uvHatRHS (J t) (AH t) (GH t) (t:ℂ) s k a) 0:=by
  obtain ⟨U,V,W⟩:=uv_hat_metric_analytic H na nc A0 G0 s k nd a
  obtain ⟨BB,XX,QQ⟩:=uv_hat_acc_analytic H na nc A0 G0 s k nd a
  have T:=real_analytic_complex (show AnalyticAt ℝ (fun t:ℝ=>t) 0 from analyticAt_id)
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (T.pow 2).neg.mul U
  · exact (T.pow 2).neg.mul V
  · exact (T.pow 2).neg.mul W
  · exact analyticAt_const
  · exact analyticAt_const.sub BB
  · exact analyticAt_const
  · exact analyticAt_const.sub (XX 0)
  · exact analyticAt_const
  · exact analyticAt_const.sub (XX 1)
  · exact analyticAt_const
  · exact analyticAt_const.sub (QQ 0)
  · exact analyticAt_const
  · exact analyticAt_const.sub (QQ 1)
  · exact analyticAt_const
  · exact analyticAt_const.sub (QQ 2)
#print axioms uv_hat_rhs_analytic
end AdS5CFT4.Gauge.STULongDual
