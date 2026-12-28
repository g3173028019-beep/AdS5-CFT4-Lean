import AdS5CFT4.Perturbative.QSCOmegaFamilyObjective

/-! The actual measured whole-cut objective is exactly the nonlinear
physical gluing, charge monodromy, and Pfaffian normalization
conditions, after all linear constants have been removed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.familyExact {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E):Prop:=
  let q:=B.bankQ g false p
  let qt:=B.bankQ g true p
  let W:=omegaPhysicalFit g q qt
  omegaPhysicalFitLoss g q qt=0∧Omega.phaseCondition (kinH (T.d p)) (B.familyMoment g p) W∧
    omegaPf (omegaConstant g q qt W)=1

theorem BuiltAnalyticTrials.familyExact_iff {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(F:∀p,T.g p=g)(p:E):
    B.familyExact g p↔B.familyObjective g p=0:=by
  rw [B.familyObjective_zero g G p, B.familyChargeResidual_zero g p, B.familyResidual_gluing g F p]
  have K:=physical_noninteger_phase_reduction g (T.d p) T.radius G (T.dLow p) T.radiusOne
      (family_dim_noninteger T p) (T.f p) (T.fAnalytic p) (B.fixedTrial g F p)
  unfold BuiltAnalyticTrials.familyExact
  exact K.trans (by tauto)

theorem BuiltAnalyticTrials.familyExact_actual {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(F:∀p,T.g p=g)(p:E)(H:B.familyExact g p):
    let V:=B.fixedTrial g F p
    let q:=B.bankQ g false p
    let qt:=B.bankQ g true p
    let W:=omegaPhysicalFit g q qt
    (∀u,Omega.OffCut g (Omega.expCoord u)→
      omegaLeftRight (Omega.actualOmega g q qt W u)∧omegaPf (Omega.actualOmega g q qt W u)=1)∧
      ∀t∈Ioo (-2*g) (2*g),
        normalizedBankConditions g (T.d p) (T.f p) V t (omegaPhysicalUpper g q qt W t)∧
        normalizedBankConditions g (T.d p) (T.f p) V t (omegaPhysicalLower g q qt W t):=
  omega_physical_fit_closure g (T.d p) T.radius G (T.dLow p) T.radiusOne
    (T.f p) (T.fAnalytic p) (B.fixedTrial g F p) H.1 H.2.2

#print axioms BuiltAnalyticTrials.familyExact_iff
#print axioms BuiltAnalyticTrials.familyExact_actual
end AdS5CFT4.Perturbative.QSC.MixedQ
