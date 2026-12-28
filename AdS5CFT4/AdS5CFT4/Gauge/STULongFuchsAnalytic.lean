import AdS5CFT4.Gauge.STULongFuchsAnalyticSource
import AdS5CFT4.Gauge.STULongFuchsState
/-! Analyticity at the actual horizon of every entry in the
physical Fuchs evolution, including solved metric derivatives.
No horizon regularity is assumed for the unknown solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
theorem hor_acc_analytic{J:ℝ→HorCoeff}{h:ℝ}(H:HorAnalytic J h)(na:(J h).A≠0)(nc:(J h).C≠0)
    (s k:ℂ)(nd:horDet (J h) s (Complex.I*k)≠0)(a:State15):
    let F:=stateFields s k a
    let x:=fun r:ℝ=>((r-h:ℝ):ℂ)
    let d:=fun r=>horMetric (J r) (x r) s k a
    AnalyticAt ℝ (fun r=>horBAccel (J r) (x r) F (d r)) h∧
      (∀i:N,AnalyticAt ℝ (fun r=>horXAccel (J r) (x r) F (d r) i) h)∧
      ∀i:N,AnalyticAt ℝ (fun r=>horQAccel (J r) (x r) F i) h:=by
  dsimp only
  have AC:=mul_ne_zero na nc
  have A:=H.A;have C:=H.C;have D:=H.D;have B:=H.Bp;have E:=H.ell
  have XP(i:N):=H.xp i
  have Q(i:N):=H.q i
  have LQ(i:N):=H.ellq i
  have U0(i:N):=hor_u_analytic H (stateFields s k a) i
  have Q0(i:N):=hor_q_analytic H nc (stateFields s k a) i
  have X:AnalyticAt ℝ (fun r:ℝ=>((r-h:ℝ):ℂ)) h:=real_analytic_complex (analyticAt_id.sub analyticAt_const)
  obtain ⟨DU,DV,DW⟩:=hor_metric_analytic H na nc s k nd a
  refine ⟨?_,?_,?_⟩
  · unfold horBAccel horBForce horFreq
    fun_prop (disch:=assumption)
  · intro i
    unfold horXAccel horXForce horFreq projectC
    fun_prop (disch:=assumption)
  · intro i
    unfold horQAccel horFreq
    fun_prop (disch:=assumption)
theorem hor_rhs_analytic{J:ℝ→HorCoeff}{h:ℝ}(H:HorAnalytic J h)(na:(J h).A≠0)(nc:(J h).C≠0)
    (s k ν:ℂ)(nd:horDet (J h) s (Complex.I*k)≠0)(a:State15):
    AnalyticAt ℝ (fun r=>horRHS (J r) ((r-h:ℝ):ℂ) s k ν a) h:=by
  obtain ⟨U,V,W⟩:=hor_metric_analytic H na nc s k nd a
  obtain ⟨BB,XX,QQ⟩:=hor_acc_analytic H na nc s k nd a
  apply analyticAt_pi_iff.mpr
  intro i
  unfold horRHS
  apply AnalyticAt.sub _ analyticAt_const
  fin_cases i
  · exact U
  · exact V
  · exact W
  · exact analyticAt_const
  · exact BB
  · exact analyticAt_const
  · exact XX 0
  · exact analyticAt_const
  · exact XX 1
  · exact analyticAt_const
  · exact QQ 0
  · exact analyticAt_const
  · exact QQ 1
  · exact analyticAt_const
  · exact QQ 2
def physicalFuchs(Q:Charge)(h:ℝ)(s k:ℂ)(r:ℝ)(a:State15):State15:=
  horRHS (physicalHor Q h r) ((r-h:ℝ):ℂ) s k (horNu Q h s) a
theorem physical_fuchs_analytic{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:State15):
    AnalyticAt ℝ (fun r=>physicalFuchs Q h s (k:ℂ) r a) h:=
  hor_rhs_analytic (actual_hor_analytic hp qp temp)
    (ofReal_ne_zero.mpr (horizonA_pos hp qp temp).ne') (ofReal_ne_zero.mpr (Ppos hp qp).ne')
    s (k:ℂ) (horNu Q h s) (true_hor_det_nonzero hp qp temp hs hk) a
#print axioms hor_rhs_analytic
#print axioms physical_fuchs_analytic
end AdS5CFT4.Gauge.STULongDual
