import AdS5CFT4.Perturbative.QSCOmegaEndpointLog

/-! Actual physical Q banks coalesce at both Zhukovsky endpoints.
Their literal wedge therefore vanishes there. The exact regular
half-sum of the physical Qω field is continuous on the entire
closed physical cut, and gluing on the open cut automatically
extends through both branch points. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem upperRoot_left_endpoint(g:ℝ)(G:0<g):upperRoot g (-(2*g))= -1:=by
  have H:-(2*g)/(2*g)= -1:=by field_simp [G.ne']
  apply Complex.ext <;>simp [upperRoot,H]

theorem upperRoot_right_endpoint(g:ℝ)(G:0<g):upperRoot g (2*g)=1:=by
  have H:2*g/(2*g)=1:=div_self (by positivity:2*g≠0)
  apply Complex.ext <;>simp [upperRoot,H]

theorem analytic_bank_endpoint(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4):
    analyticCutQRaw g f q false (-2*g)=analyticCutQRaw g f q true (-2*g)∧
      analyticCutQRaw g f q false (2*g)=analyticCutQRaw g f q true (2*g):=by
  constructor <;>unfold analyticCutQRaw analyticBankP
  · simp [upperRoot_left_endpoint g G]
  · simp [upperRoot_right_endpoint g G]

theorem analytic_wedge_endpoints(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4):
    let F:=omegaExpDensity (analyticCutQRaw g f q false) (analyticCutQRaw g f q true)
    F (Omega.cutLo g)=0∧F (Omega.cutHi g)=0:=by
  obtain ⟨L,R⟩:=analytic_bank_endpoint g G f q
  constructor <;>unfold omegaExpDensity
  · rw [Omega.cutLo,Omega.logExpReal,L]
    ext i j
    simp [Qwedge,vecMulVec]
  · rw [Omega.cutHi,Omega.logExpReal,R]
    ext i j
    simp [Qwedge,vecMulVec]

theorem normalized_trial_omega_closed_cont(g d R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (T:NormalizedPhysicalTrial g d f)(W:Mat4):
    ContinuousOn (omegaPhysicalRegular g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true) W) (Icc (-2*g) (2*g)):=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  have Q(i:Fin 4):ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i
  have J(i:Fin 4):ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true i
  obtain ⟨M,M0,H⟩:=analytic_Qwedge_holder g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic
  obtain ⟨A,B⟩:=analytic_wedge_endpoints g G f T.mixed.Q
  have K:=omega_regular_closed_cont (Omega.cutLo g) (Omega.cutHi g)
    (Omega.expReal_strictMono.monotone (by linarith [G])) (omegaExpDensity q qt)
    (omegaConstant g q qt W) (I/(2*Real.pi)) (omega_exp_cont g G q qt Q J) A B M M0 H
  exact K.comp (by unfold Omega.expReal;fun_prop)
    (fun t V=>⟨Omega.expReal_strictMono.monotone V.1,Omega.expReal_strictMono.monotone V.2⟩)

#print axioms analytic_wedge_endpoints
#print axioms normalized_trial_omega_closed_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
