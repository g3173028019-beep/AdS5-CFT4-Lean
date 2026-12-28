import AdS5CFT4.Moduli.EqualRHorizontalWave
import AdS5CFT4.Moduli.EqualRKKCurvature
/-! Actual local scalar rough Laplacian in the selected nonlinearly
fibered equal-R IIB metric. External lifted curves retain the
canonical R gauge and its true derivative. Internal directions are
the genuine round tangent frame at radius L. The circle Koszul
formula gives no diagonal lift drift at a base-normal jet, so no
undetermined connection term is hidden in the separation.
Actual local normal-frame interpretation and differentiable external
curves are explicit premises; this does not construct a global atlas
or couple the dilaton to nonzero background three-forms. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR.HopfWave
open AdS5CFT4.Protected
open MvPolynomial Complex Finset
open scoped BigOperators

/-- The actual external wave and A_R along each external normal
frame curve, with its value and true derivatives. Horizontal phase
derivative follows from the original metric θ=Lη+A/√3. -/
structure ExternalCurves where
  value:ℂ
  ψ:Fin 5→ℝ→ℂ
  ψ' :Fin 5→ℝ→ℂ
  ψ'' :Fin 5→ℝ→ℂ
  A:Fin 5→ℝ→ℝ
  A' :Fin 5→ℝ→ℝ
  α:Fin 5→ℝ→ℝ
  sameValue:∀i,ψ i 0=value
  phaseZero:∀i,α i 0=0
  waveDeriv:∀i t,HasDerivAt (ψ i) (ψ' i t) t
  waveSecond:∀i,HasDerivAt (ψ' i) (ψ'' i 0) 0
  gaugeDeriv:∀i,HasDerivAt (A i) (A' i 0) 0
  phaseDeriv:∀i t,HasDerivAt (α i) (-(A i t/Real.sqrt 3)) t

def canonicalA_R(L H a r f:ℝ)(i:Fin 5):ℝ:=
  Charge.phi H a r*RNframe L r f i Black.Ix.v/L
theorem true_RN_angle_gauge(L H a r f:ℝ)(i:Fin 5):
    canonicalA_R L H a r f i/Real.sqrt 3=
    Charge.phi H a r*RNframe L r f i Black.Ix.v/(Real.sqrt 3*L):=by
  unfold canonicalA_R
  ring

def D5Normal (m:ℝ)(D:ExternalCurves):ℂ:=
  ∑i:Fin 5,(extSign i:ℂ)*
    (D.ψ'' i 0-I*(qCanonical m:ℂ)*((D.A' i 0:ℂ)*D.value+2*(D.A i 0:ℂ)*D.ψ' i 0)-
      (qCanonical m:ℂ)^2*(D.A i 0:ℂ)^2*D.value)

theorem no_diagonal_lift_drift(L E:ℝ)(i j:Ten):
    CircleKK.gamma baseEta (Kcurv L E) i i j=0:=by
  have h(a:Base):Kcurv L E a a=0:=by linarith [Kcurv_anti L E a a]
  cases i <;>cases j <;>simp [CircleKK.gamma,h]

/-- Scalar Laplace contraction in local actual base-normal frame:
external horizontal second directional derivatives, S5 derivatives
contracted with its true rescaled round inverse metric, and
connection drift. Arbitrary actual gradient data is retained. -/
def tenScalarNormal (L E:ℝ)(p:P)(x:V)(hx:dot x x=1)(B:AdaptedHorizontal x)
    (D:ExternalCurves)(grad:Ten→ℂ):ℂ:=
  (∑i:Fin 5,(extSign i:ℂ)*deriv (deriv (liftedWave p x (D.α i) (D.ψ i))) 0)
  + D.value/(L:ℂ)^2*S5Spectral.sphereRough p x (actualFrame x hx B)
  - ∑i:Ten,∑j:Ten,(CircleKK.sg baseEta i:ℂ)*
      (CircleKK.gamma baseEta (Kcurv L E) i i j:ℂ)*grad j

theorem actual_KK_wave_split (L E m:ℝ)(p:P)(k:ℕ)(hp:p.IsHomogeneous k)
    (harm:KK.Polarization.lap p=0)(eig:chargeOp p=C (m:ℂ)*p)
    (x:V)(hx:dot x x=1)(B:AdaptedHorizontal x)(D:ExternalCurves)(grad:Ten→ℂ):
    tenScalarNormal L E p x hx B D grad=
      (D5Normal m D-((k:ℂ)*((k:ℂ)+4)/(L:ℂ)^2)*D.value)*evalReal p x:=by
  have hh(i:Fin 5):deriv (deriv (liftedWave p x (D.α i) (D.ψ i))) 0=
      covSecond m D.value (D.ψ' i 0) (D.ψ'' i 0) (D.A i 0/Real.sqrt 3) (D.A' i 0/Real.sqrt 3)*evalReal p x:=by
    have h:=actual_lifted_second p m eig x (D.α i)
      (fun t=>D.A i t/Real.sqrt 3) (fun t=>D.A' i t/Real.sqrt 3)
      (D.ψ i) (D.ψ' i) (D.ψ'' i) 0
      (D.phaseDeriv i) ((D.gaugeDeriv i).div_const (Real.sqrt 3))
      (D.waveDeriv i) (D.waveSecond i)
    rw [h.deriv,D.sameValue,rotatedWave,D.phaseZero,rotate_zero]
  unfold tenScalarNormal D5Normal
  simp_rw [no_diagonal_lift_drift,ofReal_zero,mul_zero,zero_mul,sum_const_zero,sub_zero,hh,
    physical_gauge_normalization,actual_round_harmonic p k hp harm x hx B,←mul_assoc,←sum_mul]
  ring

#print axioms true_RN_angle_gauge
#print axioms no_diagonal_lift_drift
#print axioms actual_KK_wave_split
end AdS5CFT4.Moduli.EqualR.HopfWave
