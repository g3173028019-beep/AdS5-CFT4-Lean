import AdS5CFT4.Moduli.D3VolumeWarpAnsatz
/-! Actual nonlinear reduction of the selected IIB metric/RR equations.
The self-dual five-form pseudo-action has zero F² on shell, so its
potential contribution must not be inferred by substituting the
self-duality condition into that pseudo-action. Instead the potential
and scalar force here are matched against the independently computed
ten-dimensional Einstein rows and the fixed quantized flux. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Localized Ix Real

def volumePotential(L U:ℝ):ℝ:=2*fluxScaled L U-5*curvedS L U
def scalarForce(L U:ℝ):ℝ:=curvedS L U-fluxScaled L U
theorem potential_formula(L U:ℝ):
    volumePotential L U=8/L^2*exp (-40*U/3)-20/L^2*exp (-16*U/3):=by
  unfold volumePotential fluxScaled curvedS;ring

theorem potential_jet(L U:ℝ):
    HasDerivAt (volumePotential L) ((80/3)*scalarForce L U) U:=by
  have h1:=((((hasDerivAt_id U).const_mul (-40)).div_const 3).exp.const_mul (8/L^2))
  have h2:=((((hasDerivAt_id U).const_mul (-16)).div_const 3).exp.const_mul (20/L^2))
  have e:volumePotential L=(fun t=>8/L^2*exp (-40*t/3)-20/L^2*exp (-16*t/3)):=
    funext (potential_formula L)
  rw [e]
  apply (h1.sub h2).congr_deriv
  unfold scalarForce curvedS fluxScaled
  simp only [id_eq];ring

def reducedEquations(L U a u app upp:ℝ):Prop:=
  app= -40/9*u^2∧a^2=10/9*u^2-volumePotential L U/12∧
    scalarBox a u upp=scalarForce L U

def scaledEquation(L U a u app upp:ℝ):Prop:=
  ∀i j,scaledRicci L U a u app upp i j=if i=j then scaledSource L U i else 0
theorem reduced_equations_iff(L U a u app upp:ℝ):
    scaledEquation L U a u app upp↔reducedEquations L U a u app upp:=by
  constructor
  · intro H
    have rH:=H r r
    have xH:=H (x 0) (x 0)
    have sH:=H (s 0) (s 0)
    simp [scaledRicci,scaledSource,scaledRR,scaledXX,scaledSS,δ] at rH xH sH
    have b:scalarBox a u upp=scalarForce L U:=by unfold scalarForce;linarith only [sH]
    have appE:app= -40/9*u^2:=by linarith only [rH,xH]
    have aE:a^2=10/9*u^2-volumePotential L U/12:=by
      unfold volumePotential
      linarith only [rH,xH,sH,appE]
    exact ⟨appE,aE,b⟩
  · rintro ⟨appE,aE,b⟩
    have rH:scaledRR a u app upp= -fluxScaled L U:=by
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

def physicalEinsteinEq(L:ℝ)(A U:ℝ→ℝ)(t:ℝ):Prop:=
  ∀i j,breathingRicci L A U t i j=if i=j then frameSource L (U t) i else 0

/-- Necessary and sufficient for *all actual metric components* of
the selected smooth Poincare-invariant breathing ansatz, with its
fixed self-dual F₅. The Bianchi/flux conditions were proved separately. -/
theorem physical_reduction_iff {L R t:ℝ}(lp:0<L)(ht:R<t)
    {A U Ap Up:ℝ→ℝ}{app upp:ℝ}
    (dA:∀r>R,HasDerivAt A (Ap r) r)(dU:∀r>R,HasDerivAt U (Up r) r)
    (ddA:HasDerivAt Ap app t)(ddU:HasDerivAt Up upp t):
    physicalEinsteinEq L A U t↔reducedEquations L (U t) (Ap t) (Up t) app upp:=by
  rw [←reduced_equations_iff]
  unfold physicalEinsteinEq scaledEquation
  simp only [actual_breathing_Ricci lp ht dA dU ddA ddU,actual_RR_source lp,source_factor]
  constructor
  · intro h i j
    apply mul_left_cancel₀ (exp_pos (10*U t/3)).ne'
    rw [h i j]
    split_ifs <;>ring
  · intro h i j
    rw [h i j]
    split_ifs <;>ring

/-- Canonical scalar normalization, determined by the exact reduced
Einstein/force coefficients, and not fitted to the KK mass. -/
def canonicalScale:ℝ:=sqrt (80/3:ℝ)
theorem canonicalScale_sq:canonicalScale^2=80/3:=sq_sqrt (by norm_num)
theorem canonicalScale_pos:0<canonicalScale:=sqrt_pos.mpr (by norm_num)
def phiPotential(L phi:ℝ):ℝ:=volumePotential L (phi/canonicalScale)
theorem canonical_equations (L U a u app upp:ℝ):
    reducedEquations L U a u app upp↔
    app= -(canonicalScale*u)^2/6∧
    a^2=(canonicalScale*u)^2/24-phiPotential L (canonicalScale*U)/12∧
    canonicalScale*scalarBox a u upp=
      (80/3)*scalarForce L U/canonicalScale:=by
  have e:phiPotential L (canonicalScale*U)=volumePotential L U:=by
    unfold phiPotential
    rw [mul_div_cancel_left₀ U canonicalScale_pos.ne']
  have s:canonicalScale*canonicalScale=80/3:=by rw [←pow_two,canonicalScale_sq]
  unfold reducedEquations
  simp only [e,mul_pow,canonicalScale_sq]
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨?_,?_,?_⟩
    · linarith
    · linarith
    · rw [h3]
      apply (eq_div_iff canonicalScale_pos.ne').mpr
      calc _=(canonicalScale*canonicalScale)*scalarForce L U:=by ring
        _=_:=by rw [s]
  · rintro ⟨h1,h2,h3⟩
    refine ⟨?_,?_,?_⟩
    · linarith
    · linarith
    · have h3':=(eq_div_iff canonicalScale_pos.ne').mp h3
      have e1:(80/3)*(scalarBox a u upp-scalarForce L U)=0:=by
        calc _=canonicalScale*scalarBox a u upp*canonicalScale-(80/3)*scalarForce L U:=by rw [←s];ring
          _=0:=by rw [h3',sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left (by norm_num))

#print axioms potential_jet
#print axioms physical_reduction_iff
#print axioms canonical_equations
end AdS5CFT4.Moduli.VolumeWarp
