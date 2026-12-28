import AdS5CFT4.Gauge.STULongParamHorizonSource
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Gauge.UniformRadial
open scoped BigOperators
theorem param_hor_acc_analytic(a:State15):
    let F:=stateFields 2 4 a
    let d:=fun t q=>horMetric (pH t q) (t:ℂ) 2 4 a
    RA (fun t q=>horBAccel (pH t q) (t:ℂ) F (d t q))∧
      (∀i:N,RA (fun t q=>horXAccel (pH t q) (t:ℂ) F (d t q) i))∧
      ∀i:N,RA (fun t q=>horQAccel (pH t q) (t:ℂ) F i):=by
  dsimp only
  let F:=stateFields 2 4 a
  let H:=param_hor_analytic
  let T:RA (fun t:ℝ=>fun _:ParamQ=>(t:ℂ)):=RA.radial
  let U (i:N):=param_hor_u_analytic F i
  let Q (i:N):=param_hor_q_analytic F i
  have H2:∀_:ParamQ,(2:ℂ)≠0:=fun _=>by norm_num
  have H3:∀_:ParamQ,(3:ℂ)≠0:=fun _=>by norm_num
  have H6:∀_:ParamQ,(6:ℂ)≠0:=fun _=>by norm_num
  have AC (q:ParamQ):(pH 0 q).A*(pH 0 q).C≠0:=mul_ne_zero (pH_A0 q) (pH_C0 q)
  have freq:RA (fun t q=>horFreq (pH t q) (t:ℂ) F):=
    H.D.mul (((RAn (F.s^2)).div H.A pH_A0).add ((T.mul (RAn (F.k^2))).div H.C pH_C0))
  have bforce:RA (fun t q=>horBForce (pH t q) (t:ℂ) F):=
    RA.sum univ _ fun i _=>((U i).div (RAn 3) H3).sub ((Q i).div (RAn 6) H6)
  have xforce (i:N):RA (fun t q=>horXForce (pH t q) (t:ℂ) F i):=
    ((U i).add (Q i)).sub ((RA.sum univ _ fun j _=>(U j).add (Q j)).div (RAn 3) H3)
  obtain ⟨DU,DV,DW⟩:=param_hor_metric_analytic a
  let S:=DU.add (T.mul DW)
  refine ⟨?_,?_,?_⟩
  · exact (((((T.mul H.D).mul bforce).add (freq.mul (RAn F.b.val))).sub
      (H.ell.mul (RAn F.b.dr))).sub (((T.mul H.Bp).mul S).div (RAn 2) H2))
  · intro i
    exact (((((T.mul H.D).mul (xforce i)).add (freq.mul (RAn (F.x i).val))).sub
      (H.ell.mul (RAn (F.x i).dr))).sub (((T.mul (H.xp i)).mul S).div (RAn 2) H2))
  · intro i
    have L:=((((((RAn F.t.val).add (T.mul (RAn F.z.val))).div (RAn 2) H2).sub (RAn (4*F.b.val))).add (RAn (2*(F.x i).val))).sub (T.mul (RAn F.z.val)))
    have M:=((RAn (F.s*F.v.val)).div (H.A.mul H.C) AC).add (((RAn (mom F)).div H.C pH_C0).mul L)
    exact ((freq.mul (RAn (F.q i).val)).sub ((H.ellq i).mul (RAn (F.q i).dr))).sub (((T.mul H.D).mul (H.q i)).mul M)
set_option maxHeartbeats 500000 in
theorem actual_uniform_hor_row(a:State15)(i:Fin 15):
    RA (fun t q=>physicalFuchs (paramQ q) 1 2 4 (1+t) a i):=by
  obtain ⟨U,V,W⟩:=param_hor_metric_analytic a
  obtain ⟨BB,XX,QQ⟩:=param_hor_acc_analytic a
  have C:RA (fun _ q=>horNu (paramQ q) 1 2):=RA.const _ param_ν_cont
  unfold physicalFuchs horRHS
  simp only [add_sub_cancel_left]
  change RA (fun t q=>horNumerator (pH t q) (t:ℂ) 2 4 a i-(horNu (paramQ q) 1 2+(weight i:ℂ))*a i)
  apply RA.sub _ ((C.add (RA.num _)).mul (RA.num _))
  fin_cases i
  · exact U
  · exact V
  · exact W
  · exact RAn _
  · exact BB
  · exact RAn _
  · exact XX 0
  · exact RAn _
  · exact XX 1
  · exact RAn _
  · exact QQ 0
  · exact RAn _
  · exact QQ 1
  · exact RAn _
  · exact QQ 2
#print axioms actual_uniform_hor_row
end AdS5CFT4.Gauge.STULongDual
