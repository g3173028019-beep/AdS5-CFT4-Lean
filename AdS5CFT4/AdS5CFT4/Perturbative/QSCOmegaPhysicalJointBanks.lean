import AdS5CFT4.Perturbative.QSCOmegaJointEndpoints

/-! Actual original physical Qω bank limits now hold with
unrestricted simultaneous tangential and normal variation in
the exponential complex plane, including both branch points.
The values are identified by the previously measured genuine
vertical limits, not by a new convention for the extended cut. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem normalized_closed_vertical_banks(g d R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(T:NormalizedPhysicalTrial g d f)
    (W:Mat4)(t:ℝ)(X:t∈Icc (-2*g) (2*g)):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.upperBank t e)) (𝓝[>] 0)
      (𝓝 (omegaPhysicalUpper g q qt W t))∧
    Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.lowerBank t e)) (𝓝[>] 0)
      (𝓝 (omegaPhysicalLower g q qt W t)):=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  by_cases V:t∈Ioo (-2*g) (2*g)
  · have Q(i:Fin 4):ContinuousOn (fun v=>q v i) (Omega.rapiditySegment g):=
      analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i
    have J(i:Fin 4):ContinuousOn (fun v=>qt v i) (Omega.rapiditySegment g):=
      analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true i
    obtain ⟨M,M0,H⟩:=analytic_Qwedge_holder g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic
    exact ⟨omega_physical_upper_matrix_limit g G q qt W Q J M M0 H t V,
      omega_physical_lower_matrix_limit g G q qt W Q J M M0 H t V⟩
  · have E:t= -2*g∨t=2*g:=by
      by_contra N
      push_neg at N
      exact V ⟨lt_of_le_of_ne X.1 N.1.symm,lt_of_le_of_ne X.2 N.2⟩
    obtain ⟨A,B⟩:=normalized_trial_endpoint_limits g d R G R1 f F T W t E
    obtain ⟨L,R⟩:=analytic_bank_endpoint g G f T.mixed.Q
    have K:q t=qt t:=by rcases E with rfl|rfl;exact L;exact R
    have Z:Qwedge (q t) (qt t)=0:=by
      rw [K];ext i j;simp [Qwedge,vecMulVec]
    change Tendsto _ _ (𝓝 (omegaPhysicalUpper g q qt W t))∧
      Tendsto _ _ (𝓝 (omegaPhysicalLower g q qt W t))
    unfold omegaPhysicalUpper omegaPhysicalLower
    rw [Z,smul_zero,smul_zero,add_zero]
    exact ⟨A,B⟩

theorem normalized_joint_physical_banks(g d R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(T:NormalizedPhysicalTrial g d f)
    (W:Mat4)(t:ℝ)(X:t∈Icc (-2*g) (2*g)):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    let field:=omegaField (Omega.cutLo g) (Omega.cutHi g) (omegaConstant g q qt W)
      (I/(2*Real.pi)) (omegaExpDensity q qt)
    Tendsto (fun p:ℝ×ℝ=>field ((p.1:ℂ)+I*(p.2:ℂ))) (𝓝[upperParam] (Omega.expReal t,0))
      (𝓝 (omegaPhysicalUpper g q qt W t))∧
    Tendsto (fun p:ℝ×ℝ=>field ((p.1:ℂ)+I*(p.2:ℂ))) (𝓝[lowerParam] (Omega.expReal t,0))
      (𝓝 (omegaPhysicalLower g q qt W t)):=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  let field:=omegaField (Omega.cutLo g) (Omega.cutHi g) (omegaConstant g q qt W)
    (I/(2*Real.pi)) (omegaExpDensity q qt)
  have Q(i:Fin 4):ContinuousOn (fun v=>q v i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i
  have J(i:Fin 4):ContinuousOn (fun v=>qt v i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true i
  obtain ⟨M,M0,H⟩:=analytic_Qwedge_holder g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic
  obtain ⟨A,B⟩:=analytic_wedge_endpoints g G f T.mixed.Q
  have E:Omega.expReal t∈Icc (Omega.cutLo g) (Omega.cutHi g):=
    ⟨Omega.expReal_strictMono.monotone X.1,Omega.expReal_strictMono.monotone X.2⟩
  obtain ⟨U,V,P,L⟩:=joint_cut_bank_limit_exists _ _ _ M (omegaExpDensity q qt) E A B M0 H
  let U0:=omegaConstant g q qt W+(I/(2*Real.pi):ℂ) • U
  let V0:=omegaConstant g q qt W+(I/(2*Real.pi):ℂ) • V
  have PA:Tendsto (fun p:ℝ×ℝ=>field ((p.1:ℂ)+I*(p.2:ℂ))) (𝓝[upperParam] (Omega.expReal t,0)) (𝓝 U0):=
    (P.const_smul _).const_add _
  have PB:Tendsto (fun p:ℝ×ℝ=>field ((p.1:ℂ)+I*(p.2:ℂ))) (𝓝[lowerParam] (Omega.expReal t,0)) (𝓝 V0):=
    (L.const_smul _).const_add _
  obtain ⟨C,D⟩:=normalized_closed_vertical_banks g d R G R1 f F T W t X
  have CA:Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.upperBank t e)) (𝓝[>] 0) (𝓝 U0):=by
    apply (PA.comp (upper_vertical_param (Omega.expReal t))).congr'
    filter_upwards [self_mem_nhdsWithin] with e E
    have Z:Omega.OffCut g (Omega.expCoord (Omega.upperBank t e)):=by
      rw [Omega.expCoord_upper t e E];exact Omega.offCut_upper _ _ _ E
    rw [omega_actual_field g G q qt W Q J _ Z,Omega.expCoord_upper t e E]
    rfl
  have DA:Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.lowerBank t e)) (𝓝[>] 0) (𝓝 V0):=by
    apply (PB.comp (lower_vertical_param (Omega.expReal t))).congr'
    filter_upwards [self_mem_nhdsWithin] with e E
    have Z:Omega.OffCut g (Omega.expCoord (Omega.lowerBank t e)):=by
      rw [Omega.expCoord_lower t e E];exact Omega.offCut_lower _ _ _ E
    rw [omega_actual_field g G q qt W Q J _ Z,Omega.expCoord_lower t e E]
    simp [Function.comp_def,field,sub_eq_add_neg]
  have EA:U0=omegaPhysicalUpper g q qt W t:=tendsto_nhds_unique CA C
  have EB:V0=omegaPhysicalLower g q qt W t:=tendsto_nhds_unique DA D
  exact ⟨EA ▸ PA,EB ▸ PB⟩

#print axioms normalized_closed_vertical_banks
#print axioms normalized_joint_physical_banks
end AdS5CFT4.Perturbative.QSC.MixedQ
