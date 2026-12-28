import AdS5CFT4.Gauge.GaugeDressingSurface

/-! The finite gauge action is tangent to the Gauss constrained
surface: Π is unchanged and both the scalar and the scalar momentum
rotate with the same local phase. The charge density is the
imaginary part of their Hermitian pairing, hence exactly invariant.
Consequently the differentiable Gauss generator descends to the
oriented UV flux on the constrained phase space, while its actual
Hamiltonian transformation of a UV-anchored Wilson dressing is
nonzero for nonzero charge/state. No pointwise unregulated operator
commutator, no full interacting CFT reconstruction. -/
noncomputable section
namespace AdS5CFT4.Gauge.Dressing
open Complex
open scoped ComplexConjugate

def complexCharge (q:ℝ)(φ p:ℂ):ℝ:=q*(conj φ*p).im

theorem actual_charge_complex (q φ1 φ2 p1 p2:ℝ):
    complexCharge q (φ1+I*(φ2:ℝ)) (p1+I*(p2:ℝ))=charge q φ1 φ2 p1 p2:=by
  simp [complexCharge,charge,Complex.mul_re,Complex.mul_im]
  ring <;> simp

theorem rotation_unitary (q Λ:ℝ):conj (rotation q Λ)*rotation q Λ=1:=by
  unfold rotation
  rw [←Complex.exp_conj,←Complex.exp_add]
  have E:conj (I*(q*Λ:ℝ))+I*(q*Λ:ℝ)=0:=by
    simp [mul_comm]
  rw [E,Complex.exp_zero]

theorem charge_gauge_invariant (q Λ:ℝ)(φ p:ℂ):
    complexCharge q (rotation q Λ*φ) (rotation q Λ*p)=complexCharge q φ p:=by
  unfold complexCharge
  rw [map_mul]
  have H:conj (rotation q Λ)*conj φ*(rotation q Λ*p)=conj φ*p:=by
    calc
      _=(conj (rotation q Λ)*rotation q Λ)*(conj φ*p):=by ring
      _=_:=by rw [rotation_unitary,one_mul]
  rw [H]

theorem gauss_preserved {b c q:ℝ}{PiE transverse Λ:ℝ→ℝ}{φ p:ℝ→ℂ}
    (G:∀z∈Set.uIcc b c,HasDerivAt PiE (complexCharge q (φ z) (p z)-transverse z) z):
    ∀z∈Set.uIcc b c,HasDerivAt PiE
      (complexCharge q (rotation q (Λ z)*φ z) (rotation q (Λ z)*p z)-transverse z) z:=by
  intro z hz
  rw [charge_gauge_invariant]
  exact G z hz

theorem charged_nontrivial_boundary_action {q b z:ℝ}{A Λ:ℝ→ℝ}
    (hq:q≠0)(hA:IntervalIntegrable A MeasureTheory.volume b z)
    (hΛ:∀s∈Set.uIcc b z,DifferentiableAt ℝ Λ s)
    (hD:IntervalIntegrable (deriv Λ) MeasureTheory.volume b z)
    (hUV:Λ b=1){ψ:ℂ}(hψ:ψ≠0):
    deriv (fun ε:ℝ=>dressed q b z (fun s=>A s+ε*deriv Λ s)
        (rotation q (ε*Λ z)*ψ)) 0=
      I*(q:ℝ)*dressed q b z A ψ ∧
    deriv (fun ε:ℝ=>dressed q b z (fun s=>A s+ε*deriv Λ s)
        (rotation q (ε*Λ z)*ψ)) 0≠0:=by
  rw [(true_generator_dressed_ward hA hΛ hD ψ (q:=q)).deriv,hUV,mul_one]
  constructor
  · rfl
  · unfold dressed rotation
    exact mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hq)) (mul_ne_zero (exp_ne_zero _) hψ)

#print axioms actual_charge_complex
#print axioms charge_gauge_invariant
#print axioms gauss_preserved
#print axioms charged_nontrivial_boundary_action
end AdS5CFT4.Gauge.Dressing
