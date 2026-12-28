import AdS5CFT4.Perturbative.QSCAlphaPhase
import AdS5CFT4.Perturbative.QSCKonishiRealParameters

/-! Actual selected Konishi objective with its original
real Laurent parameter restriction. The optimized
common phase is determined for every trial, not only
for successful fit points. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set
open AdS5CFT4.Perturbative.QSC.Gluing
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem physical_optimal_alpha_phase {g d:ℝ}{c:Fin 4→Polynomial ℂ}(T:PhysicalTrial g d c)
    (G:0<g)(D:4<d)(E:d<5)(s:Vec4)(Sign:PhysicalRealitySigns s)
    (R:LaurentReality s (trialLaurent g d c))
    (Q:∀z,0<z.im→T.mixed.Q (upperFlip z)=matrixReflection s d (T.mixed.Q z)):
    let A:=physical_trial_glue_packet T G D E
    ∃β:ℝ,A.alpha=physPhase ((d:ℂ)/2)*(β:ℂ):=by
  let A:=physical_trial_glue_packet T G D E
  have H(b:Bool)(t:ℝ)(i:Fin 4):trialCutQ T b (-t) i=colFlip d i*conj (trialCutQ T b t i):=
    physical_cut_reflect T s Sign R Q b t i
  have F1:∀t,A.f1 (-t)=colFlip d 0*conj (A.f1 t):=fun t=>H false t 0
  have F2:∀t,A.f2 (-t)=colFlip d 0*conj (A.f2 t):=fun t=>H true (-t) 0
  have B1:∀t,A.b1 (-t)=colFlip d 2*conj (A.b1 t):=fun t=>H false (-t) 2
  have B2:∀t,A.b2 (-t)=colFlip d 2*conj (A.b2 t):=fun t=>H true t 2
  exact optimal_phase_from_profiles g d G A F1 F2 B1 B2

theorem real_parameter_optimal_alpha(g d:ℝ)(G:0<g)(D:4<d)(E:d<5)(c:Fin 4→Polynomial ℝ):
    ∃T:PhysicalTrial g d (realTrialCoefficients c),∃β:ℝ,
      (physical_trial_glue_packet T G D E).alpha=physPhase ((d:ℂ)/2)*(β:ℂ):=by
  obtain ⟨T,R⟩:=real_parameter_trial_exists g d G D E c
  exact ⟨T,physical_optimal_alpha_phase T G D E _ kinRealitySigns (real_trial_laurent g d c) R⟩

theorem phase_loss_real_square(g d:ℝ)(G:0<g)(A:CutGluePacket g)(β:ℝ)
    (E:A.alpha=physPhase ((d:ℂ)/2)*(β:ℂ))(x:ℝ):
    A.loss (physPhase ((d:ℂ)/2)*(x:ℂ))=A.loss A.alpha+gluingC g A.b1 A.b2*(x-β)^2:=by
  have R:conj ((d:ℂ)/2)=(d:ℂ)/2:=by simp [div_eq_mul_inv,conj_two_actual]
  let p:=physPhase ((d:ℂ)/2)
  have N:normSq p=1:=by
    have H:=physPhase_unit ((d:ℂ)/2) R
    have J:=(congrArg Complex.re H)
    rw [show physPhase ((d:ℂ)/2)=p from rfl] at J
    simpa [Complex.mul_re,normSq_apply] using J
  have H:=gluing_exact_minimum g A.f1 A.b1 A.f2 A.b2 A.f1_cont A.b1_cont A.f2_cont A.b2_cont
    (A.Cpositive G) (p*(x:ℂ))
  change A.loss (p*(x:ℂ))=A.loss A.alpha+gluingC g A.b1 A.b2*normSq (p*(x:ℂ)-A.alpha) at H
  have E0:A.alpha=p*(β:ℂ):=E
  have T:normSq (p*(x:ℂ)-A.alpha)=(x-β)^2:=by
    rw [E0,show p*(x:ℂ)-p*(β:ℂ)=p*((x:ℂ)-(β:ℂ)) by ring,normSq_mul,N,one_mul,←ofReal_sub,normSq_ofReal]
    ring
  rw [T] at H
  exact H

#print axioms physical_optimal_alpha_phase
#print axioms real_parameter_optimal_alpha
#print axioms phase_loss_real_square
end AdS5CFT4.Perturbative.QSC.MixedQ
