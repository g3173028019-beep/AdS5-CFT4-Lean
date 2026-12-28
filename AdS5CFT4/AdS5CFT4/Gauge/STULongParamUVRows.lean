import AdS5CFT4.Gauge.STULongParamUVSource
import AdS5CFT4.Gauge.STULongParamMatrixLift
/-! The original UV evolution of the coupled longitudinal
fields is analytic into the continuous charge-family matrices,
with one common radial disk. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Filter AdS5CFT4.Gauge.UniformRadial AdS5CFT4.Gauge.FuchsTaylor
open scoped BigOperators Topology
theorem param_uv_acc_analytic(a:State15):
    let F:=stateFields 2 4 a
    let d:=fun t q=>uvHatMetric (pUVJ t q) (pUVA t q) (pUVG t q) (t:ℂ) 2 4 a
    RA (fun t q=>uvHatBAccel (pUVJ t q) (t:ℂ) F (d t q))∧
      (∀i:N,RA (fun t q=>uvHatXAccel (pUVJ t q) (t:ℂ) F (d t q) i))∧
      ∀i:N,RA (fun t q=>uvHatQAccel (pUVJ t q) (t:ℂ) F i):=by
  dsimp only
  let F:=stateFields 2 4 a
  let H:=param_uv_analytic.1
  let T:RA (fun t:ℝ=>fun _:ParamQ=>(t:ℂ)):=RA.radial
  let U (i:N):=param_uv_u_analytic F i
  let Q (i:N):=param_uv_q_analytic F i
  have H2:∀_:ParamQ,(2:ℂ)≠0:=fun _=>by norm_num
  have H3:∀_:ParamQ,(3:ℂ)≠0:=fun _=>by norm_num
  have H6:∀_:ParamQ,(6:ℂ)≠0:=fun _=>by norm_num
  have AC (q:ParamQ):(pUVJ 0 q).A*(pUVJ 0 q).C≠0:=mul_ne_zero (pUV_A0 q) (pUV_C0 q)
  have freq:RA (fun t q=>uvFreq (pUVJ t q) (t:ℂ) F):=
    ((T.pow 2).mul H.D).mul (((RAn (F.s^2)).div H.A pUV_A0).add ((RAn (F.k^2)).div H.C pUV_C0))
  have bforce:RA (fun t q=>uvHatBForce (pUVJ t q) (t:ℂ) F):=
    RA.sum univ _ fun i _=>((U i).div (RAn 3) H3).sub ((((T.pow 4).mul (Q i)).div (RAn 6) H6))
  have xforce (i:N):RA (fun t q=>uvHatXForce (pUVJ t q) (t:ℂ) F i):=
    ((U i).add ((T.pow 4).mul (Q i))).sub ((RA.sum univ _ fun j _=>(U j).add ((T.pow 4).mul (Q j))).div (RAn 3) H3)
  obtain ⟨DU,DV,DW⟩:=param_uv_metric_analytic a
  let S:=DU.add DW
  refine ⟨?_,?_,?_⟩
  · exact ((((H.D.mul bforce).add (freq.mul (RAn F.b.val))).sub
      (H.ell.mul (RAn F.b.dr))).sub ((H.Bp.mul S).div (RAn 2) H2))
  · intro i
    exact ((((H.D.mul (xforce i)).add (freq.mul (RAn (F.x i).val))).sub
      (H.ell.mul (RAn (F.x i).dr))).sub (((H.xp i).mul S).div (RAn 2) H2))
  · intro i
    have L:=((RAn ((F.t.val-F.z.val)/2)).add ((T.pow 2).mul (RAn (-4*F.b.val+2*(F.x i).val))))
    have M:=((RAn (F.s*F.v.val)).div (H.A.mul H.C) AC).add (((RAn (mom F)).div H.C pUV_C0).mul L)
    exact ((freq.mul (RAn (F.q i).val)).sub ((H.ellq i).mul (RAn (F.q i).dr))).sub ((((T.pow 2).mul H.D).mul (H.q i)).mul M)
theorem actual_uniform_uv_row(a:State15)(i:Fin 15):
    RA (fun t q=>physicalUVRHS (paramQ q) 1 2 4 t a i):=by
  obtain ⟨U,V,W⟩:=param_uv_metric_analytic a
  obtain ⟨BB,XX,QQ⟩:=param_uv_acc_analytic a
  let T:RA (fun t:ℝ=>fun _:ParamQ=>(t:ℂ)):=RA.radial
  unfold physicalUVRHS
  change RA (fun t q=>uvHatRHS (pUVJ t q) (pUVA t q) (pUVG t q) (t:ℂ) 2 4 a i)
  fin_cases i
  · exact ((T.pow 2).neg).mul U
  · exact ((T.pow 2).neg).mul V
  · exact ((T.pow 2).neg).mul W
  · exact RAn _
  · exact (RAn _).sub BB
  · exact RAn _
  · exact (RAn _).sub (XX 0)
  · exact RAn _
  · exact (RAn _).sub (XX 1)
  · exact RAn _
  · exact (RAn _).sub (QQ 0)
  · exact RAn _
  · exact (RAn _).sub (QQ 1)
  · exact RAn _
  · exact (RAn _).sub (QQ 2)
theorem param_uv_unit(t:ℝ)(q:ParamQ)(j:Fin 15):
    uvRankOperator (paramQ q) 1 2 4 t (stdVec j)=physicalUVRHS (paramQ q) 1 2 4 t (stdVec j):=by
  rw [uv_operator_sum]
  simp [stdVec,Pi.single_apply]
theorem actual_param_uv_analytic_family:
    ∃A:ℝ→C(ParamQ,End State15),AnalyticAt ℝ A 0∧
      ∀ᶠ t in 𝓝 (0:ℝ),∀q:ParamQ,A t q=uvRankOperator (paramQ q) 1 2 4 t:=by
  apply matrix_family_analytic
  intro i j
  exact (actual_uniform_uv_row (stdVec j) i).congr fun t q=>congrFun (param_uv_unit t q j).symm i
#print axioms actual_param_uv_analytic_family
end AdS5CFT4.Gauge.STULongDual
