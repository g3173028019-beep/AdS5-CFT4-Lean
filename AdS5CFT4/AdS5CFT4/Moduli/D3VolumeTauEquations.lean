import AdS5CFT4.Moduli.D3VolumeTauKinetic
import AdS5CFT4.Moduli.D3VolumeWarpReduction
/-! The simultaneous non-linear breathing plus axion--dilaton
equations of the actual fixed-F5 ten-dimensional Poincare-invariant
ansatz. The source reduction is from the original trace-reversed
IIB Einstein and scalar wave equations. The breathing equation
retains its genuine stabilized potential, with τ sourcing the
external metric but not directly sourcing the volume scalar. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Localized Ix Real
def scaledTauEquation(L U a u app upp K:ℝ):Prop:=
  ∀i j,scaledRicci L U a u app upp i j=
    (if i=j then scaledSource L U i else 0)+(if i=r∧j=r then K else 0)
def reducedTauEinstein(L U a u app upp K:ℝ):Prop:=
    app= -40/9*u^2-K/3∧
    a^2=10/9*u^2+K/12-volumePotential L U/12∧
    scalarBox a u upp=scalarForce L U
theorem reducedTau_iff (L U a u app upp K:ℝ):
    scaledTauEquation L U a u app upp K↔reducedTauEinstein L U a u app upp K:=by
  constructor
  · intro H
    have rH:=H r r
    have xH:=H (x 0) (x 0)
    have sH:=H (s 0) (s 0)
    simp [scaledRicci,scaledSource,scaledRR,scaledXX,scaledSS,δ] at rH xH sH
    have b:scalarBox a u upp=scalarForce L U:=by unfold scalarForce;linarith only [sH]
    have appE:app= -40/9*u^2-K/3:=by linarith only [rH,xH]
    have aE:a^2=10/9*u^2+K/12-volumePotential L U/12:=by
      unfold volumePotential
      linarith only [rH,xH,sH,appE]
    exact ⟨appE,aE,b⟩
  · rintro ⟨appE,aE,b⟩
    have rH:scaledRR a u app upp= -fluxScaled L U+K:=by
      unfold scaledRR
      unfold scalarForce at b
      unfold volumePotential at aE
      linarith only [appE,aE,b]
    have xH:scaledXX a u app upp= -fluxScaled L U:=by
      unfold scaledXX
      unfold scalarForce at b
      unfold volumePotential at aE
      linarith only [appE,aE,b]
    have sH:scaledSS L U a u upp=fluxScaled L U:=by
      unfold scaledSS scalarForce at *
      linarith only [b]
    intro i j
    cases i<;>cases j<;>simp [scaledRicci,scaledSource,rH,xH,sH,δ]
    all_goals split_ifs <;>simp_all [Localized.δ]
def physicalTauEinstein (L:ℝ)(A U φ χ:ℝ→ℝ)(t:ℝ):Prop:=
    ∀i j,breathingRicci L A U t i j=
      (if i=j then frameSource L (U t) i else 0)+tauMixed L A U φ χ t i j
def physicalTauScalar (L:ℝ)(A U φ χ:ℝ→ℝ)(t:ℝ):Prop:=
    scalarLaplace10 L A U φ t-exp (2*φ t)*scalarDot10 L A U χ χ t=0∧
    scalarLaplace10 L A U χ t+2*scalarDot10 L A U φ χ t=0
def reducedTauScalar (a φ p q pp qq:ℝ):Prop:=
    pp+4*a*p-exp (2*φ)*q^2=0∧qq+4*a*q+2*p*q=0
theorem actual_tau_Einstein_reduction {L R t:ℝ}(lp:0<L)(ht:R<t)
    {A U Ap Up:ℝ→ℝ}{app upp:ℝ}
    (dA:∀r>R,HasDerivAt A (Ap r) r)(dU:∀r>R,HasDerivAt U (Up r) r)
    (ddA:HasDerivAt Ap app t)(ddU:HasDerivAt Up upp t)(φ χ:ℝ→ℝ):
    physicalTauEinstein L A U φ χ t↔
      reducedTauEinstein L (U t) (Ap t) (Up t) app upp (tauKin (deriv φ t) (deriv χ t) (φ t)):=by
  rw [←reducedTau_iff]
  unfold physicalTauEinstein scaledTauEquation
  simp only [actual_breathing_Ricci lp ht dA dU ddA ddU,actual_RR_source lp,source_factor,actual_tau_mixed]
  constructor
  · intro h i j
    apply mul_left_cancel₀ (exp_pos (10*U t/3)).ne'
    rw [h i j]
    split_ifs <;>ring
  · intro h i j
    rw [h i j]
    split_ifs <;>ring
theorem actual_tau_scalar_reduction {L R t:ℝ}(ht:R<t)
    {A U Ap Up φ χ P Q:ℝ→ℝ}{pp qq:ℝ}
    (dA:HasDerivAt A (Ap t) t)(dU:HasDerivAt U (Up t) t)
    (dφ:∀r>R,HasDerivAt φ (P r) r)(dχ:∀r>R,HasDerivAt χ (Q r) r)
    (ddφ:HasDerivAt P pp t)(ddχ:HasDerivAt Q qq t):
    physicalTauScalar L A U φ χ t↔reducedTauScalar (Ap t) (φ t) (P t) (Q t) pp qq:=by
  unfold physicalTauScalar reducedTauScalar
  rw [actual_scalar_laplacian ht dA dU dφ ddφ,actual_scalar_laplacian ht dA dU dχ ddχ]
  simp only [actual_scalar_dot,(dφ t ht).deriv,(dχ t ht).deriv]
  have p:0<exp (10*U t/3):=exp_pos _
  have e:exp (10*U t/3)*(pp+4*Ap t*P t)-exp (2*φ t)*(exp (10*U t/3)*Q t*Q t)=
      exp (10*U t/3)*(pp+4*Ap t*P t-exp (2*φ t)*(Q t)^2):=by ring
  have f:exp (10*U t/3)*(qq+4*Ap t*Q t)+2*(exp (10*U t/3)*P t*Q t)=
      exp (10*U t/3)*(qq+4*Ap t*Q t+2*P t*Q t):=by ring
  rw [e,f]
  simp [p.ne']
theorem actual_joint_nonlinear_equations {L R t:ℝ}(lp:0<L)(ht:R<t)
    {A U Ap Up φ χ P Q:ℝ→ℝ}{app upp pp qq:ℝ}
    (dA:∀r>R,HasDerivAt A (Ap r) r)(dU:∀r>R,HasDerivAt U (Up r) r)
    (dφ:∀r>R,HasDerivAt φ (P r) r)(dχ:∀r>R,HasDerivAt χ (Q r) r)
    (ddA:HasDerivAt Ap app t)(ddU:HasDerivAt Up upp t)(ddφ:HasDerivAt P pp t)(ddχ:HasDerivAt Q qq t):
    physicalTauEinstein L A U φ χ t∧physicalTauScalar L A U φ χ t↔
      reducedTauEinstein L (U t) (Ap t) (Up t) app upp (tauKin (P t) (Q t) (φ t))∧
      reducedTauScalar (Ap t) (φ t) (P t) (Q t) pp qq:=by
  rw [actual_tau_Einstein_reduction lp ht dA dU ddA ddU,
    actual_tau_scalar_reduction ht (dA t ht) (dU t ht) dφ dχ ddφ ddχ,
    (dφ t ht).deriv,(dχ t ht).deriv]
theorem actual_axion_current_jet {A φ Q:ℝ→ℝ}{t a p qq:ℝ}
    (dA:HasDerivAt A a t)(dφ:HasDerivAt φ p t)(dQ:HasDerivAt Q qq t):
    HasDerivAt (fun r=>exp (4*A r+2*φ r)*Q r)
      (exp (4*A t+2*φ t)*(qq+4*a*Q t+2*p*Q t)) t:=by
  apply ((((dA.const_mul 4).fun_add (dφ.const_mul 2)).exp).fun_mul dQ).congr_deriv
  ring
#print axioms actual_tau_Einstein_reduction
#print axioms actual_tau_scalar_reduction
#print axioms actual_joint_nonlinear_equations
#print axioms actual_axion_current_jet
end AdS5CFT4.Moduli.VolumeWarp
