import AdS5CFT4.Perturbative.QSCOmegaFamilyResidual

/-! A conditional selection theorem on the actual whole-cut nonlinear
physical Qω problem, after exactly eliminating the finite constant modes.
Compactness concerns the original analytic Laurent family with a common
true tail/transfer construction; convergence of residuals is a hypothesis.
It is not a theorem that finite numerical collocations provide it. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem BuiltAnalyticTrials.familyResidual_gluing {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(F:∀p,T.g p=g)(p:E):
    (∀t∈Ioo (-2*g) (2*g),B.familyResidual g p t=0)↔
      physicalFirstGluing g (T.d p) (T.f p) (B.fixedTrial g F p) (B.familyMode g p):=by
  unfold physicalFirstGluing
  constructor <;>intro H t P
  · have K:=sub_eq_zero.mp (H t P)
    change omegaPhysicalRegular g (B.bankQ g false p) (B.bankQ g true p) (B.familyMode g p) t*ᵥ
      chiAction (B.bankQ g false p t)=B.bankQ g true p t at K
    rw [normalized_trial_bank_raising g (T.d p) (T.f p) (B.fixedTrial g F p) false t]
    exact K
  · have K:=H t P
    rw [normalized_trial_bank_raising g (T.d p) (T.f p) (B.fixedTrial g F p) false t] at K
    exact sub_eq_zero.mpr K

theorem BuiltAnalyticTrials.familySelection {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(x:ℕ→E)
    (A:Tendsto (fun n=>B.familyChargeResidual g (x n)) atTop (𝓝 0))
    (D:∀t∈Ioo (-2*g) (2*g),Tendsto (fun n=>B.familyResidual g (x n) t) atTop (𝓝 0)):
    ∃p:E,B.familyChargeResidual g p=0∧∀t∈Ioo (-2*g) (2*g),B.familyResidual g p t=0:=by
  obtain ⟨p,k,K,H⟩:=CompactSpace.tendsto_subseq x
  have L:∀{Y:Type} [TopologicalSpace Y] [T2Space Y],∀f:E→Y,∀z:Y,
      Continuous f→Tendsto (fun n=>f (x n)) atTop (𝓝 z)→f p=z:=by
    intro Y _ _ f z C J
    exact tendsto_nhds_unique (C.continuousAt.tendsto.comp H) (J.comp K.tendsto_atTop)
  refine ⟨p,L _ _ (B.familyChargeResidual_cont g G) A,?_⟩
  intro t P
  exact L _ _ (B.familyResidual_cont g G t (Ioo_subset_Icc_self P)) (D t P)

theorem BuiltAnalyticTrials.familySelection_actual {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(F:∀p,T.g p=g)(x:ℕ→E)
    (A:Tendsto (fun n=>B.familyChargeResidual g (x n)) atTop (𝓝 0))
    (D:∀t∈Ioo (-2*g) (2*g),Tendsto (fun n=>B.familyResidual g (x n) t) atTop (𝓝 0)):
    ∃p:E,let V:=B.fixedTrial g F p
      let q:=B.bankQ g false p
      let qt:=B.bankQ g true p
      let W:=omegaPhysicalFit g q qt
      omegaPhysicalFitLoss g q qt=0 ∧ Omega.phaseCondition (kinH (T.d p)) (B.familyMoment g p) W ∧
      (∀u,Omega.OffCut g (Omega.expCoord u)→
        omegaLeftRight (Omega.actualOmega g q qt W u)∧omegaPf (Omega.actualOmega g q qt W u)=1)∧
      ∀t∈Ioo (-2*g) (2*g),
        normalizedBankConditions g (T.d p) (T.f p) V t (omegaPhysicalUpper g q qt W t)∧
        normalizedBankConditions g (T.d p) (T.f p) V t (omegaPhysicalLower g q qt W t):=by
  obtain ⟨p,C,H⟩:=B.familySelection g G x A D
  let V:=B.fixedTrial g F p
  have K:kinPhaseSupport (B.familyMoment g p) ∧
      B.familyMoment g p 0 1*B.familyMoment g p 2 3=(Complex.sin ((Real.pi:ℂ)*(T.d p:ℂ)/2))^2:=
    (B.familyChargeResidual_zero g p).mp C
  have J:physicalFirstGluing g (T.d p) (T.f p) V (B.familyMode g p):=
    (B.familyResidual_gluing g F p).mp H
  obtain ⟨Z,P,U⟩:=
    (physical_noninteger_phase_reduction g (T.d p) T.radius G (T.dLow p) T.radiusOne
      (family_dim_noninteger T p) (T.f p) (T.fAnalytic p) V).mpr ⟨K.1,K.2,J⟩
  exact ⟨p,Z,P,omega_physical_fit_closure g (T.d p) T.radius G (T.dLow p)
    T.radiusOne (T.f p) (T.fAnalytic p) V Z U⟩

#print axioms BuiltAnalyticTrials.familySelection
#print axioms BuiltAnalyticTrials.familySelection_actual
end AdS5CFT4.Perturbative.QSC.MixedQ
