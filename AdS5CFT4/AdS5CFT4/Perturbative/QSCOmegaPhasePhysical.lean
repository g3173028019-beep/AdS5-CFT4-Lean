import AdS5CFT4.Perturbative.QSCKonishiOmegaPhasePf

/-! The fitted physical Qω constant mode must also satisfy the
original large-rapidity monodromy phase. In the noninteger case
this reduces to a literal pair of cut moments and one known scalar,
with no remaining free constant mode. At integer resonance division
by sin is forbidden and the correct branches are kept. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

def physicalFirstGluing(g d:ℝ)(f:Fin 4→ℂ→ℂ)(T:NormalizedPhysicalTrial g d f)(W:Mat4):Prop:=
  ∀t∈Ioo (-2*g) (2*g),omegaPhysicalRegular g
    (analyticCutQRaw g f T.mixed.Q false) (analyticCutQRaw g f T.mixed.Q true) W t*ᵥ
      analyticBankDual g f T.mixed.Q false t=analyticCutQRaw g f T.mixed.Q true t

theorem physical_gluing_fit_identify(g d R:ℝ)(G:0<g)(D:4<d)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(T:NormalizedPhysicalTrial g d f)
    (W:Mat4)(S:omegaLeftRight W)(H:physicalFirstGluing g d f T W):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    omegaPhysicalFitLoss g q qt=0∧omegaPhysicalFit g q qt=W:=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  let v:=omegaPhysicalTarget g q qt
  let ρ:=omegaTargetWeight v
  let k:OmegaCoeff:=![W 0 1,W 0 2,W 0 3,W 1 3,W 2 3]
  have K:omegaMode k=W:=omega_mode_coordinates W S
  have Q(i:Fin 4):ContinuousOn (fun t=>q t i) (Icc (-2*g) (2*g)):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i
  have I:=normalized_trial_cut_independent g d R G D R1 f F T
  obtain ⟨M,V⟩:=physical_trial_target_good g d R G R1 f F T
  obtain ⟨A,B⟩:=omega_target_weight g (-2*g) (2*g) v M
  have E:∀t∈Ioo (-2*g) (2*g),omegaModeAction k (q t)=v t:=by
    intro t Tt
    unfold omegaModeAction
    rw [K]
    apply (physical_target_eq_iff g q qt W t Tt).mpr
    rw [←normalized_trial_bank_raising g d f T false t]
    exact H t Tt
  have Z:omegaPhysicalFitLoss g q qt=0:=
    (omega_mode_fit_zero_iff (-2*g) (2*g) q Q I ρ A v B V).mpr ⟨k,E⟩
  obtain ⟨W0,_,U⟩:∃!W:Mat4,omegaLeftRight W∧physicalFirstGluing g d f T W:=
    (omega_physical_fit_zero g d R G D R1 f F T).2.mp Z
  have L:physicalFirstGluing g d f T (omegaPhysicalFit g q qt):=
    (omega_physical_fit_zero g d R G D R1 f F T).1.mp Z
  exact ⟨Z,(U _ ⟨omega_mode_left_right _,L⟩).trans (U W ⟨S,H⟩).symm⟩

theorem physical_noninteger_phase_reduction(g d R:ℝ)(G:0<g)(D:4<d)(R1:1<R)(N:∀n:ℤ,d≠n)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(T:NormalizedPhysicalTrial g d f):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    let J:=Omega.momentMatrix g q qt
    let W:=omegaPhysicalFit g q qt
    (omegaPhysicalFitLoss g q qt=0∧Omega.phaseCondition (kinH d) J W∧
      omegaPf (omegaConstant g q qt W)=1)↔
      kinPhaseSupport J∧J 0 1*J 2 3=(Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2))^2∧
        physicalFirstGluing g d f T (kinPhaseMode d J):=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  let J:=Omega.momentMatrix g q qt
  let W:=omegaPhysicalFit g q qt
  have S:Jᵀ= -J:=Omega.moment_skew g q qt
  have L:omegaLeftRight W:=omega_mode_left_right _
  change (_∧Omega.phaseCondition (kinH d) J W∧omegaPf (W+J)=1)↔_
  constructor
  · rintro ⟨Z,P,B⟩
    obtain ⟨A,E⟩:=(kin_phase_mode_read d J W N S L).mp P
    have H:physicalFirstGluing g d f T W:=(omega_physical_fit_zero g d R G D R1 f F T).1.mp Z
    refine ⟨A,(kin_phase_unit_pf d N J A).mp ?_,E ▸ H⟩
    rwa [←E]
  · rintro ⟨A,B,H⟩
    have M:omegaLeftRight (kinPhaseMode d J):=omega_mode_left_right _
    obtain ⟨Z,E⟩:=physical_gluing_fit_identify g d R G D R1 f F T (kinPhaseMode d J) M H
    change W=kinPhaseMode d J at E
    refine ⟨Z,(kin_phase_mode_read d J W N S L).mpr ⟨A,E⟩,?_⟩
    rw [E]
    exact (kin_phase_unit_pf d N J A).mpr B

theorem physical_odd_phase_reduction(g d R:ℝ)(G:0<g)(D:4<d)(R1:1<R)(n:ℤ)(N:d=2*(n:ℝ)+1)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(T:NormalizedPhysicalTrial g d f):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    let J:=Omega.momentMatrix g q qt
    let W:=omegaPhysicalFit g q qt
    (omegaPhysicalFitLoss g q qt=0∧Omega.phaseCondition (kinH d) J W∧
      omegaPf (omegaConstant g q qt W)=1)↔
      omegaPf J=1∧physicalFirstGluing g d f T 0:=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  let J:=Omega.momentMatrix g q qt
  let W:=omegaPhysicalFit g q qt
  have P:Omega.phaseCondition (kinH d) J W↔W=0:=by rw [N,kin_phase_odd_mode]
  change (_∧_∧omegaPf (W+J)=1)↔_
  rw [P]
  constructor
  · rintro ⟨Z,E,B⟩
    have H:physicalFirstGluing g d f T W:=(omega_physical_fit_zero g d R G D R1 f F T).1.mp Z
    rw [E,zero_add] at B
    exact ⟨B,E ▸ H⟩
  · rintro ⟨B,H⟩
    obtain ⟨Z,E⟩:=physical_gluing_fit_identify g d R G D R1 f F T 0 (by simp [omegaLeftRight]) H
    change W=0 at E
    exact ⟨Z,E,by rw [E,zero_add];exact B⟩

#print axioms physical_gluing_fit_identify
#print axioms physical_noninteger_phase_reduction
#print axioms physical_odd_phase_reduction
end AdS5CFT4.Perturbative.QSC.MixedQ
