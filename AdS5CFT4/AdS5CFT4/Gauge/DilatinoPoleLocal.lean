import AdS5CFT4.Gauge.DilatinoPoleHorizon
import Mathlib.Analysis.ODE.ExistUnique
/-! A genuine local solution for arbitrary two complex horizon
amplitudes. The regular cancellation is not just counting
undetermined Taylor coefficients. Use Mathlib Picard existence
on the autonomous system, with the independent radial coordinate
as one of its variables. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoPole
open Real Complex Set Filter
abbrev E:=ℝ × (ℂ × ℂ)
def flow(L H m:ℝ)(x:E):E:=⟨1,pRHS L H x.1 m x.2.1 x.2.2,qRHS H x.1 m x.2.1⟩
theorem actual_smooth {L H:ℝ}(hl:0<L)(hh:0<H)(m:ℝ)(p q:ℂ):
    ContDiffAt ℝ 1 (flow L H m) (H,p,q):=by
  let x₀:E:=(H,p,q)
  have R:ContDiffAt ℝ 1 (fun x:E=>x.1) x₀:=by fun_prop
  have P:ContDiffAt ℝ 1 (fun x:E=>x.2.1) x₀:=by fun_prop
  have Q:ContDiffAt ℝ 1 (fun x:E=>x.2.2) x₀:=by fun_prop
  have H0:H≠0:=hh.ne'
  have lH0:L^2*H^3≠0:=by positivity
  have lH1:L^2*H^2≠0:=by positivity
  have F:ContDiffAt ℝ 1 (fun x:E=>commonFactor L H x.1) x₀:=by
    unfold commonFactor
    fun_prop (disch:=first | exact lH1 | positivity)
  have C:ContDiffAt ℝ 1 (fun x:E=>pCoeff L H x.1) x₀:=by
    unfold pCoeff
    fun_prop (disch:=first | exact lH0 | positivity)
  have D:ContDiffAt ℝ 1 (fun x:E=>qCoeff H x.1 m) x₀:=by
    unfold qCoeff
    fun_prop (disch:=exact H0)
  have R':ContDiffAt ℝ 1 (fun x:E=>(x.1:ℂ)) x₀:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ R
  have F':ContDiffAt ℝ 1 (fun x:E=>(commonFactor L H x.1:ℂ)) x₀:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ F
  have C':ContDiffAt ℝ 1 (fun x:E=>(pCoeff L H x.1:ℂ)) x₀:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ C
  have D':ContDiffAt ℝ 1 (fun x:E=>(qCoeff H x.1 m:ℂ)) x₀:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ D
  have c0:(commonFactor L H H:ℂ)≠0:=ofReal_ne_zero.mpr (factor_positive hl hh hh).ne'
  have h0:(H:ℂ)≠0:=ofReal_ne_zero.mpr H0
  have F0:commonFactor L H H≠0:=(factor_positive hl hh hh).ne'
  have Finv:ContDiffAt ℝ 1 (fun x:E=>(commonFactor L H x.1)⁻¹) x₀:=F.inv F0
  have Finv':ContDiffAt ℝ 1 (fun x:E=>((commonFactor L H x.1)⁻¹:ℝ)) x₀:=Finv
  have FinvC:ContDiffAt ℝ 1 (fun x:E=>(((commonFactor L H x.1)⁻¹:ℝ):ℂ)) x₀:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ Finv'
  have A:ContDiffAt ℝ 1 (fun x:E=>pRHS L H x.1 m x.2.1 x.2.2) x₀:=by
    unfold pRHS
    simp only [div_eq_mul_inv,←Complex.ofReal_inv]
    exact ((C'.mul P).add (D'.mul Q)).neg.mul FinvC
  have Qc:ContDiffAt ℝ 1 (fun x:E=>m*H/x.1+m) x₀:=by
    exact (contDiffAt_const.div R H0).add contDiffAt_const
  have Qc':ContDiffAt ℝ 1 (fun x:E=>((m*H/x.1+m:ℝ):ℂ)) x₀:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ Qc
  have B:ContDiffAt ℝ 1 (fun x:E=>qRHS H x.1 m x.2.1) x₀:=by
    unfold qRHS
    simp only [←Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_add]
    exact Qc'.mul P
  exact contDiffAt_const.prodMk (A.prodMk B)
theorem actual_local_pair {L H:ℝ}(hl:0<L)(hh:0<H)(m:ℝ)(P Q:ℂ):
    ∃p q:ℝ→ℂ,p H=P ∧ q H=Q ∧ ∃ε>0,ε<H ∧
      ∀r∈Ioo (H-ε) (H+ε),
        HasDerivAt p (pRHS L H r m (p r) (q r)) r ∧ HasDerivAt q (qRHS H r m (p r)) r:=by
  obtain ⟨u,hU,δ,hδ,J⟩:=ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
    (actual_smooth hl hh m P Q) H
  let s:=Ioo (H-δ) (H+δ)
  have xD(r:ℝ)(hr:r∈s):HasDerivAt (fun r=>(u r).1) 1 r:=
    (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt r (J r hr)
  have x0:(u H).1=H:=congrArg Prod.fst hU
  have X:s.EqOn (fun r=>(u r).1) (fun r=>r):=by
    apply IsOpen.eqOn_of_deriv_eq (x:=H) isOpen_Ioo (convex_Ioo ..).isPreconnected
    · exact fun r hr=>(xD r hr).differentiableAt.differentiableWithinAt
    · exact differentiableOn_id
    · intro r hr;rw [(xD r hr).deriv,deriv_id'']
    · change H-δ<H ∧ H<H+δ;constructor <;>linarith
    · exact x0
  let Pmap:ℝ→ℂ:=fun r=>(u r).2.1
  let Qmap:ℝ→ℂ:=fun r=>(u r).2.2
  let pCLM: E →L[ℝ] ℂ:=(ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))
  let qCLM: E →L[ℝ] ℂ:=(ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))
  let ε:=min δ (H/2)
  have hε:0<ε:=lt_min hδ (by linarith)
  have hεH:ε<H:=(min_le_right ..).trans_lt (by linarith)
  refine ⟨Pmap,Qmap,congrArg (fun x:E=>x.2.1) hU,congrArg (fun x:E=>x.2.2) hU,ε,hε,hεH,?_⟩
  intro r hr
  have hrs:r∈s:=by
    have M:ε≤δ:=min_le_left ..
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have A:=pCLM.hasFDerivAt.comp_hasDerivAt r (J r hrs)
  have B:=qCLM.hasFDerivAt.comp_hasDerivAt r (J r hrs)
  change HasDerivAt Pmap (pRHS L H (u r).1 m (Pmap r) (Qmap r)) r at A
  change HasDerivAt Qmap (qRHS H (u r).1 m (Pmap r)) r at B
  have Xr:(u r).1=r:=X hrs
  rw [Xr] at A B
  exact ⟨A,B⟩
#print axioms actual_smooth
#print axioms actual_local_pair
end AdS5CFT4.Gauge.DilatinoPole
