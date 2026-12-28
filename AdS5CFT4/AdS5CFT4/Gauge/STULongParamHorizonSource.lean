import AdS5CFT4.Gauge.STULongParamHorizonCoeff
/-! Uniform analytic original horizon constraints. Explicit
arithmetic closure terms prevent unfolding the large physical
coefficient expressions during proof search. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Gauge.UniformRadial
open scoped BigOperators
abbrev RAn(c:ℂ):RA (fun (_:ℝ) (_:ParamQ)=>c):=RA.num c
theorem param_hor_det_analytic(s p:ℂ):RA (fun t q=>horDet (pH t q) s p):=
  ((param_hor_analytic.α.mul (RAn (p^2))).div param_hor_analytic.C pH_C0).sub
    ((param_hor_analytic.γ.mul (RAn (s^2))).div param_hor_analytic.A pH_A0)
theorem param_hor_u_analytic(F:FourierFields)(i:N):RA (fun t q=>horUForce (pH t q) F i):=
  (param_hor_analytic.U0 i).mul (RAn (-4*F.b.val-(F.x i).val))
theorem param_hor_q_analytic(F:FourierFields)(i:N):RA (fun t q=>horQForce (pH t q) (t:ℂ) F i):=by
  let H:=param_hor_analytic
  let T:RA (fun t:ℝ=>fun _:ParamQ=>(t:ℂ)):=RA.radial
  exact ((H.Y0 i).div H.C pH_C0).mul
    (((((RAn 2).mul (H.q i)).mul (RAn (mom F))).mul (RAn (F.q i).val)).add
    (((H.q i).pow 2).mul ((RAn (-4*F.b.val+2*(F.x i).val)).sub (T.mul (RAn F.z.val)))))
theorem param_hor_source_analytic(F:FourierFields):
    (RA (fun t q=>(horSource (pH t q) (t:ℂ) F).u))∧
    (RA (fun t q=>(horSource (pH t q) (t:ℂ) F).v))∧
    RA (fun t q=>(horSource (pH t q) (t:ℂ) F).w):=by
  let H:=param_hor_analytic
  let T:RA (fun t:ℝ=>fun _:ParamQ=>(t:ℂ)):=RA.radial
  have Xs:RA (fun t q=>∑i:N,(pH t q).xp i*F.s*(F.x i).val):=
    RA.sum univ _ (fun i _=>((H.xp i).mul (RAn F.s)).mul (RAn (F.x i).val))
  have Xp:RA (fun t q=>∑i:N,(pH t q).xp i*mom F*(F.x i).val):=
    RA.sum univ _ (fun i _=>((H.xp i).mul (RAn (mom F))).mul (RAn (F.x i).val))
  have Xd:RA (fun t q=>∑i:N,(pH t q).xp i*(F.x i).dr):=
    RA.sum univ _ (fun i _=>(H.xp i).mul (RAn (F.x i).dr))
  have Qd:RA (fun t q=>∑i:N,(pH t q).Y0 i*(pH t q).q i*(F.q i).dr):=
    RA.sum univ _ (fun i _=>((H.Y0 i).mul (H.q i)).mul (RAn (F.q i).dr))
  have U:RA (fun t q=>∑i:N,horUForce (pH t q) F i):=RA.sum univ _ (fun i _=>param_hor_u_analytic F i)
  have Q:RA (fun t q=>∑i:N,horQForce (pH t q) (t:ℂ) F i):=RA.sum univ _ (fun i _=>param_hor_q_analytic F i)
  have d0:∀q,(pH 0 q).A*(pH 0 q).C≠0:=fun q=>mul_ne_zero (pH_A0 q) (pH_C0 q)
  have H2:∀_:ParamQ,(2:ℂ)≠0:=fun _=>by norm_num
  refine ⟨?_,?_,?_⟩
  · change RA (fun t q=>12*(pH t q).Bp*F.s*F.b.val+_+_ - _)
    exact (((((RAn 12).mul H.Bp).mul (RAn F.s)).mul (RAn F.b.val)).add Xs |>.add
      (((H.α.mul (RAn (mom F))).div H.C pH_C0).mul (RAn F.v.val))).sub
      (((H.α.sub (T.mul H.γ)).mul (RAn F.s) |>.mul (RAn F.z.val)).div (RAn 2) H2)
  · exact ((((T.mul (((((RAn 12).mul H.Bp).mul (RAn (mom F))).mul (RAn F.b.val)).add Xp)).add Qd).sub
      ((((T.mul H.γ).mul (RAn F.s)).div H.A pH_A0).mul (RAn F.v.val))).sub
      (((((T.mul H.γ).sub H.α).mul (RAn (mom F))).mul (RAn F.t.val)).div (RAn 2) H2))
  · have V:=(((RAn (F.s^2*F.z.val)).div H.A pH_A0).sub
        ((RAn ((mom F)^2*F.t.val)).div H.C pH_C0)).sub
        ((RAn (2*F.s*mom F*F.v.val)).div (H.A.mul H.C) d0)
    exact ((((((RAn 24).mul H.Bp).mul (RAn F.b.dr)).add ((RAn 2).mul Xd)).add (((RAn 2).mul H.D).mul U)).sub
      (H.D.mul Q)).add (((RAn 2).mul H.D).mul V)
theorem param_hor_metric_analytic(a:State15):
    let d:=fun t q=>horMetric (pH t q) (t:ℂ) 2 4 a
    RA (fun t q=>(d t q).u)∧RA (fun t q=>(d t q).v)∧RA (fun t q=>(d t q).w):=by
  dsimp only
  let H:=param_hor_analytic
  have D:=param_hor_det_analytic 2 (I*4)
  obtain ⟨U,V,W⟩:=param_hor_source_analytic (stateFields 2 4 a)
  refine ⟨?_,?_,?_⟩
  · exact ((((((H.α.neg.mul (RAn 2)).div H.A pH_A0).mul U).sub
      (((H.α.mul (RAn (I*4))).div H.C pH_C0).mul V)).sub
      (((RAn ((2:ℂ)^2)).div H.A pH_A0).mul W))).div D pH_det0
  · exact (((((H.α.mul (RAn (I*4))).mul U).add ((H.γ.mul (RAn 2)).mul V)).add
      ((RAn (I*4*2)).mul W))).div D pH_det0
  · exact ((((((H.γ.mul (RAn 2)).div H.A pH_A0).mul U).add
      (((H.γ.mul (RAn (I*4))).div H.C pH_C0).mul V)).add
      (((RAn ((I*4)^2)).div H.C pH_C0).mul W))).div D pH_det0
#print axioms param_hor_metric_analytic
end AdS5CFT4.Gauge.STULongDual
