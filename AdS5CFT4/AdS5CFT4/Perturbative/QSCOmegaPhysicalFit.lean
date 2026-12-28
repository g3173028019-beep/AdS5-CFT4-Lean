import AdS5CFT4.Perturbative.QSCOmegaPhysicalModeTarget

/-! Literal normalized physical nonlinear Qω problem with its five
constant ω unknowns exactly removed. The remaining objective is a
nonnegative measured cut norm in the analytic Laurent trial, plus one
asymptotic scalar Pf constraint. No unknown existence is inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

def omegaPhysicalFitCoeff(g:ℝ)(q qt:ℝ→Vec4):OmegaCoeff:=
  omegaModeFit (-2*g) (2*g) q (omegaTargetWeight (omegaPhysicalTarget g q qt))
    (omegaPhysicalTarget g q qt)

def omegaPhysicalFit(g:ℝ)(q qt:ℝ→Vec4):Mat4:=omegaMode (omegaPhysicalFitCoeff g q qt)

def omegaPhysicalFitLoss(g:ℝ)(q qt:ℝ→Vec4):ℝ:=
  omegaModeLoss (-2*g) (2*g) q (omegaTargetWeight (omegaPhysicalTarget g q qt))
    (omegaPhysicalTarget g q qt) (omegaPhysicalFitCoeff g q qt)

theorem omega_physical_fit_zero(g d R:ℝ)(G:0<g)(D:4<d)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(T:NormalizedPhysicalTrial g d f):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    let J:=fun W:Mat4=>∀t∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W t*ᵥ
      analyticBankDual g f T.mixed.Q false t=qt t
    (omegaPhysicalFitLoss g q qt=0↔J (omegaPhysicalFit g q qt))∧
      (omegaPhysicalFitLoss g q qt=0↔∃!W:Mat4,omegaLeftRight W∧J W):=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  let v:=omegaPhysicalTarget g q qt
  let ρ:=omegaTargetWeight v
  let c:=omegaPhysicalFitCoeff g q qt
  let J:=fun W:Mat4=>∀t∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W t*ᵥ
    analyticBankDual g f T.mixed.Q false t=qt t
  change (omegaPhysicalFitLoss g q qt=0↔J (omegaMode c))∧
    (omegaPhysicalFitLoss g q qt=0↔∃!W:Mat4,omegaLeftRight W∧J W)
  have Q(i:Fin 4):ContinuousOn (fun t=>q t i) (Icc (-2*g) (2*g)):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i
  have I:CutIndependent q (-2*g) (2*g):=normalized_trial_cut_independent g d R G D R1 f F T
  obtain ⟨V,C⟩:=physical_trial_target_good g d R G R1 f F T
  obtain ⟨H,E⟩:=omega_target_weight g (-2*g) (2*g) v V
  have M(k:OmegaCoeff):J (omegaMode k)↔∀t∈Ioo (-2*g) (2*g),omegaModeAction k (q t)=v t:=by
    unfold J omegaModeAction v
    constructor <;>intro L t Tt
    · apply (physical_target_eq_iff g q qt (omegaMode k) t Tt).mpr
      rw [←normalized_trial_bank_raising g d f T false t]
      exact L t Tt
    · rw [normalized_trial_bank_raising g d f T false t]
      exact (physical_target_eq_iff g q qt (omegaMode k) t Tt).mp (L t Tt)
  have A:omegaPhysicalFitLoss g q qt=0↔J (omegaMode c):=by
    rw [M]
    exact omega_loss_zero_iff_cut (-2*g) (2*g) q Q ρ H v E C c
  refine ⟨A,?_⟩
  constructor
  · intro Z
    refine ⟨omegaMode c,⟨omega_mode_left_right c,A.mp Z⟩,?_⟩
    intro W K
    let k:OmegaCoeff:=![W 0 1,W 0 2,W 0 3,W 1 3,W 2 3]
    have WW:omegaMode k=W:=omega_mode_coordinates W K.1
    have JJ:J (omegaMode k):=WW.symm ▸ K.2
    have U:omegaModeLoss (-2*g) (2*g) q ρ v k=0:=
      (omega_loss_zero_iff_cut (-2*g) (2*g) q Q ρ H v E C k).mpr ((M k).mp JJ)
    by_contra N
    have NN:k≠c:=by intro p;exact N (WW.symm.trans (congrArg omegaMode p))
    have L:=omega_mode_fit_unique (-2*g) (2*g) q Q I ρ H v E k NN
    change omegaPhysicalFitLoss g q qt<omegaModeLoss (-2*g) (2*g) q ρ v k at L
    rw [Z,U] at L
    exact (lt_irrefl _ L)
  · rintro ⟨W,⟨S,JW⟩,_⟩
    apply (omega_mode_fit_zero_iff (-2*g) (2*g) q Q I ρ H v E C).mpr
    let k:OmegaCoeff:=![W 0 1,W 0 2,W 0 3,W 1 3,W 2 3]
    have WW:omegaMode k=W:=omega_mode_coordinates W S
    exact ⟨k,(M k).mp (WW.symm ▸ JW)⟩

/-- With the unique mode fitted to the actual cut, only one scalar
asymptotic Pf constraint remains. The previous physical analytic
closure gives both gluing equations on both genuine banks. -/
theorem omega_physical_fit_closure(g d R:ℝ)(G:0<g)(D:4<d)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(T:NormalizedPhysicalTrial g d f)
    (Z:omegaPhysicalFitLoss g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true)=0)
    (P:omegaPf (omegaConstant g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true) (omegaPhysicalFit g
        (analyticCutQRaw g f T.mixed.Q false) (analyticCutQRaw g f T.mixed.Q true)))=1):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    let W:=omegaPhysicalFit g q qt
    (∀u,Omega.OffCut g (Omega.expCoord u)→
      omegaLeftRight (Omega.actualOmega g q qt W u)∧omegaPf (Omega.actualOmega g q qt W u)=1)∧
    ∀t∈Ioo (-2*g) (2*g),
      normalizedBankConditions g d f T t (omegaPhysicalUpper g q qt W t)∧
      normalizedBankConditions g d f T t (omegaPhysicalLower g q qt W t):=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  let W:=omegaPhysicalFit g q qt
  have J:∀t∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W t*ᵥ
      analyticBankDual g f T.mixed.Q false t=qt t:=
    (omega_physical_fit_zero g d R G D R1 f F T).1.mp Z
  obtain ⟨A,B⟩:=normalized_trial_omega_closure g d R G R1 f F T W
    (omega_mode_left_right _) P J
  exact ⟨A,fun t V=>(B t V).2.2⟩

#print axioms omega_physical_fit_zero
#print axioms omega_physical_fit_closure
end AdS5CFT4.Perturbative.QSC.MixedQ
