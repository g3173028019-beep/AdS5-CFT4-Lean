import AdS5CFT4.Gauge.STULongParamExteriorCoeff
/-! Joint continuity of the entire literal original exterior
longitudinal matrix; no separate analytic interpolation in
the charge parameter is introduced. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
theorem param_ext_source_cont{z:HX}(zp:0<z.1)(F:FourierFields):
    ContinuousAt (fun z=>(horSource (pHJ z) (z.1:ℂ) F).u) z∧
    ContinuousAt (fun z=>(horSource (pHJ z) (z.1:ℂ) F).v) z∧
    ContinuousAt (fun z=>(horSource (pHJ z) (z.1:ℂ) F).w) z:=by
  have H:=param_hor_joint_cont zp
  have A:=H.A;have C:=H.C;have D:=H.D;have α:=H.α;have γ:=H.γ
  have B:=H.Bp
  have Xp (i:N):=H.xp i
  have Y (i:N):=H.Y0 i
  have Q (i:N):=H.q i
  have U (i:N):=H.U0 i
  have T:ContinuousAt (fun z:HX=>(z.1:ℂ)) z:=(Complex.continuous_ofReal.comp continuous_fst).continuousAt
  have H0:=pHJ_A_ne zp;have H1:=pHJ_C_ne zp
  have H2:=mul_ne_zero H0 H1
  refine ⟨?_,?_,?_⟩ <;>simp only [horSource,horUForce,horQForce,Fin.sum_univ_three] <;>fun_prop (disch:=assumption)
theorem param_ext_metric_cont{z:HX}(zp:0<z.1)(a:State15):
    ContinuousAt (fun z=>(horMetric (pHJ z) (z.1:ℂ) 2 4 a).u) z∧
    ContinuousAt (fun z=>(horMetric (pHJ z) (z.1:ℂ) 2 4 a).v) z∧
    ContinuousAt (fun z=>(horMetric (pHJ z) (z.1:ℂ) 2 4 a).w) z:=by
  have H:=param_hor_joint_cont zp
  have A:=H.A;have C:=H.C;have α:=H.α;have γ:=H.γ
  have H0:=pHJ_A_ne zp;have H1:=pHJ_C_ne zp
  have H2:=pHJ_det_ne zp
  have D:ContinuousAt (fun z=>horDet (pHJ z) 2 (I*4)) z:=by unfold horDet;fun_prop (disch:=assumption)
  obtain ⟨U,V,W⟩:=param_ext_source_cont zp (stateFields 2 4 a)
  refine ⟨?_,?_,?_⟩ <;>simp only [horMetric,horSolve] <;>fun_prop (disch:=assumption)
theorem param_ext_acc_cont{z:HX}(zp:0<z.1)(a:State15):
    let F:=stateFields 2 4 a
    let d:=fun z=>horMetric (pHJ z) (z.1:ℂ) 2 4 a
    ContinuousAt (fun x=>horBAccel (pHJ x) (x.1:ℂ) F (d x)) z∧
    (∀i:N,ContinuousAt (fun x=>horXAccel (pHJ x) (x.1:ℂ) F (d x) i) z)∧
    ∀i:N,ContinuousAt (fun x=>horQAccel (pHJ x) (x.1:ℂ) F i) z:=by
  dsimp only
  have H:=param_hor_joint_cont zp
  have A:=H.A;have C:=H.C;have D:=H.D;have B:=H.Bp;have L:=H.ell
  have X (i:N):=H.xp i
  have Q (i:N):=H.q i
  have Y (i:N):=H.Y0 i
  have U (i:N):=H.U0 i
  have LQ (i:N):=H.ellq i
  have T:ContinuousAt (fun z:HX=>(z.1:ℂ)) z:=(Complex.continuous_ofReal.comp continuous_fst).continuousAt
  have H0:=pHJ_A_ne zp;have H1:=pHJ_C_ne zp
  have H2:=mul_ne_zero H0 H1
  obtain ⟨DU,DV,DW⟩:=param_ext_metric_cont zp a
  refine ⟨?_,?_,?_⟩
  · simp only [horBAccel,horBForce,horFreq,horUForce,horQForce,Fin.sum_univ_three]
    fun_prop (disch:=first | assumption | norm_num)
  · intro i
    simp only [horXAccel,horXForce,horFreq,horUForce,horQForce,projectC,Fin.sum_univ_three]
    fun_prop (disch:=first | assumption | norm_num)
  · intro i
    simp only [horQAccel,horFreq]
    fun_prop (disch:=first | assumption | norm_num)
theorem param_ext_fuchs_cont{z:HX}(zp:0<z.1)(a:State15):
    ContinuousAt (fun z:HX=>physicalFuchs (paramQ z.2) 1 2 4 (1+z.1) a) z:=by
  obtain ⟨U,V,W⟩:=param_ext_metric_cont zp a
  obtain ⟨BB,XX,QQ⟩:=param_ext_acc_cont zp a
  have H:ContinuousAt (fun z:HX=>horNu (paramQ z.2) 1 2) z:=(param_ν_cont.comp continuous_snd).continuousAt
  apply continuousAt_pi.mpr
  intro i
  unfold physicalFuchs horRHS
  simp only [add_sub_cancel_left]
  change ContinuousAt (fun z=>horNumerator (pHJ z) (z.1:ℂ) 2 4 a i-(horNu (paramQ z.2) 1 2+(weight i:ℂ))*a i) _
  apply ContinuousAt.sub _ (by fun_prop)
  fin_cases i
  · exact U
  · exact V
  · exact W
  · exact continuousAt_const
  · exact BB
  · exact continuousAt_const
  · exact XX 0
  · exact continuousAt_const
  · exact XX 1
  · exact continuousAt_const
  · exact QQ 0
  · exact continuousAt_const
  · exact QQ 1
  · exact continuousAt_const
  · exact QQ 2
theorem actual_param_exterior_matrix_cont{z:HX}(zp:0<z.1):
    ContinuousAt (fun z:HX=>fuchsOperator (paramQ z.2) 1 2 4 (1+z.1)) z:=by
  have H (j:Fin 15):ContinuousAt (fun z:HX=>physicalFuchs (paramQ z.2) 1 2 4 (1+z.1) (stdVec j)) z:=
    param_ext_fuchs_cont zp _
  unfold fuchsOperator
  have T (j:Fin 15):ContinuousAt (fun z:HX=>fuchsRankOne j (physicalFuchs (paramQ z.2) 1 2 4 (1+z.1) (stdVec j))) z:=
    (fuchsRankOne j).continuous.continuousAt.comp (H j)
  fun_prop
#print axioms actual_param_exterior_matrix_cont
end AdS5CFT4.Gauge.STULongDual
