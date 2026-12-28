import AdS5CFT4.Perturbative.QSCOmegaEndpointFieldLimit
import AdS5CFT4.Perturbative.QSCOmegaClosedGluing

/-! Bind the endpoint Cauchy integral to the *original* periodic
rapidity field and its actual two logarithmic bank trajectories.
Both banks coalesce at a genuine short-cut branch point, with
same limit as the regular value; no artificial endpoint gluing
or guessed finite-PV assignment is needed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_actual_closed_endpoint(g:ℝ)(G:0<g)(q qt:ℝ→Vec4)(W:Mat4)(t M:ℝ)
    (T:t∈Icc (-2*g) (2*g))(M0:0≤M)
    (Q:∀i,ContinuousOn (fun v=>q v i) (Omega.rapiditySegment g))
    (J:∀i,ContinuousOn (fun v=>qt v i) (Omega.rapiditySegment g))
    (Z:omegaExpDensity q qt (Omega.expReal t)=0)
    (H:∀y∈Omega.cutSegment g,‖omegaExpDensity q qt y-omegaExpDensity q qt (Omega.expReal t)‖≤
      M*Real.sqrt |y-Omega.expReal t|):
    Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.upperBank t e)) (𝓝[>] 0)
      (𝓝 (omegaPhysicalRegular g q qt W t))∧
    Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.lowerBank t e)) (𝓝[>] 0)
      (𝓝 (omegaPhysicalRegular g q qt W t)):=by
  have X:Omega.expReal t∈Icc (Omega.cutLo g) (Omega.cutHi g):=
    ⟨Omega.expReal_strictMono.monotone T.1,Omega.expReal_strictMono.monotone T.2⟩
  have F:=omega_endpoint_field_limit (Omega.cutLo g) (Omega.cutHi g) (Omega.expReal t) M
    (omegaExpDensity q qt) X (omega_exp_cont g G q qt Q J) Z M0 H
    (omegaConstant g q qt W) (I/(2*Real.pi))
  constructor
  · apply (F.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with e E
    have U:Omega.OffCut g (Omega.expCoord (Omega.upperBank t e)):=by
      rw [Omega.expCoord_upper t e E];exact Omega.offCut_upper _ _ _ E
    rw [omega_actual_field g G q qt W Q J _ U,Omega.expCoord_upper t e E]
  · have L:Tendsto (fun e:ℝ=> -e) (𝓝[>] 0) (𝓝 0):=by
      simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    apply (F.comp L).congr'
    filter_upwards [self_mem_nhdsWithin] with e E
    have U:Omega.OffCut g (Omega.expCoord (Omega.lowerBank t e)):=by
      rw [Omega.expCoord_lower t e E];exact Omega.offCut_lower _ _ _ E
    rw [omega_actual_field g G q qt W Q J _ U,Omega.expCoord_lower t e E]
    simp [Function.comp_def,sub_eq_add_neg]

theorem normalized_trial_endpoint_limits(g d R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (T:NormalizedPhysicalTrial g d f)(W:Mat4)(t:ℝ)(E:t= -2*g∨t=2*g):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.upperBank t e)) (𝓝[>] 0)
      (𝓝 (omegaPhysicalRegular g q qt W t))∧
    Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.lowerBank t e)) (𝓝[>] 0)
      (𝓝 (omegaPhysicalRegular g q qt W t)):=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  have X:t∈Icc (-2*g) (2*g):=by rcases E with rfl|rfl <;>constructor <;>linarith
  have Q(i:Fin 4):ContinuousOn (fun v=>q v i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i
  have J(i:Fin 4):ContinuousOn (fun v=>qt v i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true i
  obtain ⟨M,M0,H⟩:=analytic_Qwedge_holder g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic
  obtain ⟨A,B⟩:=analytic_wedge_endpoints g G f T.mixed.Q
  exact omega_actual_closed_endpoint g G q qt W t M X M0 Q J
    (by rcases E with rfl|rfl;exact A;exact B)
    (H _ ⟨Omega.expReal_strictMono.monotone X.1,Omega.expReal_strictMono.monotone X.2⟩)

#print axioms omega_actual_closed_endpoint
#print axioms normalized_trial_endpoint_limits
end AdS5CFT4.Perturbative.QSC.MixedQ
