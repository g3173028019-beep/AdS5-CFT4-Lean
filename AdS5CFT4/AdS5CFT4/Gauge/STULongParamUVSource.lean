import AdS5CFT4.Gauge.STULongParamUVCoeff
/-! Uniform analytic exact UV-regularized Cramer source for
the same compact charge family, retaining every original
matter contribution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Gauge.UniformRadial
open scoped BigOperators
theorem param_uv_det_analytic(s p:ℂ):RA (fun t q=>horDet (pUVJ t q) s p):=by
  let H:=param_uv_analytic.1
  exact ((H.α.mul (RAn (p^2))).div H.C pUV_C0).sub ((H.γ.mul (RAn (s^2))).div H.A pUV_A0)
theorem param_uv_u_analytic(F:FourierFields)(i:N):RA (fun t q=>uvUForce (pUVJ t q) F i):=
  (param_uv_analytic.1.U0 i).mul (RAn (-4*F.b.val-(F.x i).val))
theorem param_uv_q_analytic(F:FourierFields)(i:N):RA (fun t q=>uvHatQForce (pUVJ t q) (t:ℂ) F i):=by
  let H:=param_uv_analytic.1
  let T:RA (fun t:ℝ=>fun _:ParamQ=>(t:ℂ)):=RA.radial
  exact ((H.Y0 i).div H.C pUV_C0).mul
    (((((RAn 2).mul (H.q i)).mul (RAn (mom F))).mul (RAn (F.q i).val)).add
    (((H.q i).pow 2).mul (((T.pow 2).mul (RAn (-4*F.b.val+2*(F.x i).val))).sub (RAn F.z.val))))
theorem param_uv_source_analytic(F:FourierFields):
    (RA (fun t q=>(uvHatSource (pUVJ t q) (pUVA t q) (pUVG t q) (t:ℂ) F).u))∧
    (RA (fun t q=>(uvHatSource (pUVJ t q) (pUVA t q) (pUVG t q) (t:ℂ) F).v))∧
    RA (fun t q=>(uvHatSource (pUVJ t q) (pUVA t q) (pUVG t q) (t:ℂ) F).w):=by
  let H:=param_uv_analytic.1
  let AH:=param_uv_analytic.2.1
  let GH:=param_uv_analytic.2.2
  let T:RA (fun t:ℝ=>fun _:ParamQ=>(t:ℂ)):=RA.radial
  have Xs:RA (fun t q=>∑i:N,(pUVJ t q).xp i*F.s*(F.x i).val):=
    RA.sum univ _ (fun i _=>((H.xp i).mul (RAn F.s)).mul (RAn (F.x i).val))
  have Xp:RA (fun t q=>∑i:N,(pUVJ t q).xp i*mom F*(F.x i).val):=
    RA.sum univ _ (fun i _=>((H.xp i).mul (RAn (mom F))).mul (RAn (F.x i).val))
  have Xd:RA (fun t q=>∑i:N,(pUVJ t q).xp i*(F.x i).dr):=
    RA.sum univ _ (fun i _=>(H.xp i).mul (RAn (F.x i).dr))
  have Qd:RA (fun t q=>∑i:N,(pUVJ t q).Y0 i*(pUVJ t q).q i*(F.q i).dr):=
    RA.sum univ _ (fun i _=>((H.Y0 i).mul (H.q i)).mul (RAn (F.q i).dr))
  have U:RA (fun t q=>∑i:N,uvUForce (pUVJ t q) F i):=RA.sum univ _ (fun i _=>param_uv_u_analytic F i)
  have Q:RA (fun t q=>∑i:N,uvHatQForce (pUVJ t q) (t:ℂ) F i):=RA.sum univ _ (fun i _=>param_uv_q_analytic F i)
  have d0:∀q,(pUVJ 0 q).A*(pUVJ 0 q).C≠0:=fun q=>mul_ne_zero (pUV_A0 q) (pUV_C0 q)
  have H2:∀_:ParamQ,(2:ℂ)≠0:=fun _=>by norm_num
  refine ⟨?_,?_,?_⟩
  · exact (((((RAn 12).mul H.Bp).mul (RAn F.s)).mul (RAn F.b.val)).add Xs |>.add
      (((AH.mul (RAn (mom F))).div H.C pUV_C0).mul (RAn F.v.val))).sub
      (((AH.sub GH).mul (RAn F.s) |>.mul (RAn F.z.val)).div (RAn 2) H2)
  · exact ((((((RAn 12).mul H.Bp).mul (RAn (mom F))).mul (RAn F.b.val)).add Xp).add ((T.pow 2).mul Qd)).sub
      (((GH.mul (RAn F.s)).div H.A pUV_A0).mul (RAn F.v.val)) |>.sub
      ((((GH.sub AH).mul (RAn (mom F))).mul (RAn F.t.val)).div (RAn 2) H2)
  · have V:=(((RAn (F.s^2*F.z.val)).div H.A pUV_A0).sub
        ((RAn ((mom F)^2*F.t.val)).div H.C pUV_C0)).sub
        ((RAn (2*F.s*mom F*F.v.val)).div (H.A.mul H.C) d0)
    exact ((((((RAn 24).mul H.Bp).mul (RAn F.b.dr)).add ((RAn 2).mul Xd)).add (((RAn 2).mul H.D).mul U)).sub
      (((T.pow 4).mul H.D).mul Q)).add (((RAn 2).mul H.D).mul V)
theorem param_uv_metric_analytic(a:State15):
    let d:=fun t q=>uvHatMetric (pUVJ t q) (pUVA t q) (pUVG t q) (t:ℂ) 2 4 a
    RA (fun t q=>(d t q).u)∧RA (fun t q=>(d t q).v)∧RA (fun t q=>(d t q).w):=by
  dsimp only
  let H:=param_uv_analytic.1
  have D:=param_uv_det_analytic 2 (I*4)
  obtain ⟨U,V,W⟩:=param_uv_source_analytic (stateFields 2 4 a)
  refine ⟨?_,?_,?_⟩
  · exact ((((((H.α.neg.mul (RAn 2)).div H.A pUV_A0).mul U).sub
      (((H.α.mul (RAn (I*4))).div H.C pUV_C0).mul V)).sub
      (((RAn ((2:ℂ)^2)).div H.A pUV_A0).mul W))).div D pUV_det0
  · exact (((((H.α.mul (RAn (I*4))).mul U).add ((H.γ.mul (RAn 2)).mul V)).add
      ((RAn (I*4*2)).mul W))).div D pUV_det0
  · exact ((((((H.γ.mul (RAn 2)).div H.A pUV_A0).mul U).add
      (((H.γ.mul (RAn (I*4))).div H.C pUV_C0).mul V)).add
      (((RAn ((I*4)^2)).div H.C pUV_C0).mul W))).div D pUV_det0
#print axioms param_uv_metric_analytic
end AdS5CFT4.Gauge.STULongDual
