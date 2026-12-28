import AdS5CFT4.Gauge.STULongFuchsAnalyticBG
/-! Holomorphic/real-analytic constraint numerators and metric
solve at the regularized horizon. These are the actual fields
of the exact longitudinal reduction. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
theorem hor_det_analytic{J:ℝ→HorCoeff}{h:ℝ}(H:HorAnalytic J h)(na:(J h).A≠0)(nc:(J h).C≠0)(s p:ℂ):
    AnalyticAt ℝ (fun r=>horDet (J r) s p) h:=by
  have A:=H.A;have C:=H.C;have a:=H.α;have g:=H.γ
  unfold horDet
  fun_prop (disch:=assumption)
theorem hor_u_analytic{J:ℝ→HorCoeff}{h:ℝ}(H:HorAnalytic J h)(F:FourierFields)(i:N):
    AnalyticAt ℝ (fun r=>horUForce (J r) F i) h:=by
  have U:=H.U0 i
  unfold horUForce;fun_prop
theorem hor_q_analytic{J:ℝ→HorCoeff}{h:ℝ}(H:HorAnalytic J h)(nc:(J h).C≠0)(F:FourierFields)(i:N):
    AnalyticAt ℝ (fun r=>horQForce (J r) ((r-h:ℝ):ℂ) F i) h:=by
  have Y:=H.Y0 i;have C:=H.C;have q:=H.q i
  have X:AnalyticAt ℝ (fun r:ℝ=>((r-h:ℝ):ℂ)) h:=real_analytic_complex (analyticAt_id.sub analyticAt_const)
  unfold horQForce
  fun_prop (disch:=assumption)
theorem hor_source_analytic{J:ℝ→HorCoeff}{h:ℝ}(H:HorAnalytic J h)(na:(J h).A≠0)(nc:(J h).C≠0)(F:FourierFields):
    let S:=fun r=>horSource (J r) ((r-h:ℝ):ℂ) F
    AnalyticAt ℝ (fun r=>(S r).u) h∧AnalyticAt ℝ (fun r=>(S r).v) h∧AnalyticAt ℝ (fun r=>(S r).w) h:=by
  dsimp only
  have AC:=mul_ne_zero na nc
  have A:=H.A;have C:=H.C;have D:=H.D;have aa:=H.α;have gg:=H.γ
  have B:=H.Bp
  have Xp(i:N):=H.xp i
  have Y(i:N):=H.Y0 i
  have q(i:N):=H.q i
  have U(i:N):=hor_u_analytic H F i
  have Q(i:N):=hor_q_analytic H nc F i
  have X:AnalyticAt ℝ (fun r:ℝ=>((r-h:ℝ):ℂ)) h:=real_analytic_complex (analyticAt_id.sub analyticAt_const)
  have U0:AnalyticAt ℝ (fun r=>∑i:N,horUForce (J r) F i) h:=Finset.analyticAt_fun_sum _ (fun i _=>U i)
  have Q0:AnalyticAt ℝ (fun r=>∑i:N,horQForce (J r) ((r-h:ℝ):ℂ) F i) h:=Finset.analyticAt_fun_sum _ (fun i _=>Q i)
  refine ⟨?_,?_,?_⟩ <;>simp only [horSource] <;>fun_prop (disch:=assumption)
theorem hor_metric_analytic{J:ℝ→HorCoeff}{h:ℝ}(H:HorAnalytic J h)(na:(J h).A≠0)(nc:(J h).C≠0)(s k:ℂ)
    (nd:horDet (J h) s (Complex.I*k)≠0)(a:State15):
    let d:=fun r=>horMetric (J r) ((r-h:ℝ):ℂ) s k a
    AnalyticAt ℝ (fun r=>(d r).u) h∧AnalyticAt ℝ (fun r=>(d r).v) h∧AnalyticAt ℝ (fun r=>(d r).w) h:=by
  have A:=H.A;have C:=H.C;have aa:=H.α;have gg:=H.γ
  have D:=hor_det_analytic H na nc s (Complex.I*k)
  obtain ⟨U,V,W⟩:=hor_source_analytic H na nc (stateFields s k a)
  dsimp only
  refine ⟨?_,?_,?_⟩ <;>simp only [horMetric,horSolve] <;>fun_prop (disch:=assumption)
#print axioms hor_source_analytic
#print axioms hor_metric_analytic
end AdS5CFT4.Gauge.STULongDual
