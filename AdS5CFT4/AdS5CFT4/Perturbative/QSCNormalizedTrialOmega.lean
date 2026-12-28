import AdS5CFT4.Perturbative.QSCOmegaNormalizedClosure

/-! Selected physical Konishi normalized Qω trial. All cut regularity,
unit Pfaffian away from the cut, left-right matrix equality, and both
upper/lower-index gluing equations on the *actual* two banks derive
from a single regular lower-index nonlinear equation plus constant
zero-mode shape and asymptotic Pf normalization. Existence of a zero
of that remaining nonlinear equation is expressly not asserted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

def analyticBankDual(g:ℝ)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)(b:Bool)(t:ℝ):Vec4:=
  upQ (analyticBankP g f b t) (q ((t:ℂ)+I/2))

theorem normalized_trial_bank_raising(g d:ℝ)(f:Fin 4→ℂ→ℂ)(T:NormalizedPhysicalTrial g d f)
    (b:Bool)(t:ℝ):
    analyticBankDual g f T.mixed.Q b t=chiAction (analyticCutQRaw g f T.mixed.Q b t):=
  T.mixed.raising _ (by norm_num [Complex.add_im,Complex.div_im]) _

def normalizedBankConditions(g d:ℝ)(f:Fin 4→ℂ→ℂ)(T:NormalizedPhysicalTrial g d f)(t:ℝ)(A:Mat4):Prop:=
  omegaLeftRight A∧omegaPf A=1∧
    A*ᵥanalyticBankDual g f T.mixed.Q false t=analyticCutQRaw g f T.mixed.Q true t∧
    A⁻¹*ᵥanalyticCutQRaw g f T.mixed.Q false t=analyticBankDual g f T.mixed.Q true t

theorem normalized_trial_omega_closure(g d R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (T:NormalizedPhysicalTrial g d f)(W:Mat4)(S:omegaLeftRight W)
    (P:omegaPf (omegaConstant g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true) W)=1)
    (J:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true) W v*ᵥanalyticBankDual g f T.mixed.Q false v=
        analyticCutQRaw g f T.mixed.Q true v):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    (∀u,Omega.OffCut g (Omega.expCoord u)→
      omegaLeftRight (Omega.actualOmega g q qt W u)∧omegaPf (Omega.actualOmega g q qt W u)=1)∧
    (∀v∈Ioo (-2*g) (2*g),
      (Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.upperBank v e))
        (𝓝[>] 0) (𝓝 (omegaPhysicalUpper g q qt W v)))∧
      (Tendsto (fun e:ℝ=>Omega.actualOmega g q qt W (Omega.lowerBank v e))
        (𝓝[>] 0) (𝓝 (omegaPhysicalLower g q qt W v)))∧
      normalizedBankConditions g d f T v (omegaPhysicalUpper g q qt W v)∧
      normalizedBankConditions g d f T v (omegaPhysicalLower g q qt W v)):=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  have Q(i:Fin 4):ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i
  have Q1(i:Fin 4):ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true i
  obtain ⟨M,M0,H⟩:=analytic_Qwedge_holder g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic
  have K:∀v∈Ioo (-2*g) (2*g),omegaPhysicalRegular g q qt W v*ᵥchiAction (q v)=qt v:=by
    intro v V
    rw [←normalized_trial_bank_raising g d f T false v]
    exact J v V
  constructor
  · exact omega_normalized_offcut_gluing_constraints g G q qt W S P Q Q1 M M0 H K
  · intro v V
    refine ⟨omega_physical_upper_matrix_limit g G q qt W Q Q1 M M0 H v V,
      omega_physical_lower_matrix_limit g G q qt W Q Q1 M M0 H v V,?_⟩
    have L(c:ℂ):normalizedBankConditions g d f T v
        (omegaPhysicalRegular g q qt W v+c • Qwedge (q v) (qt v)):=by
      unfold normalizedBankConditions
      rw [normalized_trial_bank_raising g d f T false v,normalized_trial_bank_raising g d f T true v]
      exact omega_normalized_cut_bank_gluing g G q qt W S P Q Q1 M M0 H K v V c
    exact ⟨L (-1/2),L (1/2)⟩

#print axioms normalized_trial_bank_raising
#print axioms normalized_trial_omega_closure
end AdS5CFT4.Perturbative.QSC.MixedQ
