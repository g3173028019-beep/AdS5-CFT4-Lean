import AdS5CFT4.Protected.TauDiskContactMellin
import AdS5CFT4.Protected.TauDiskSourceCoordinates
import AdS5CFT4.Moduli.D3Newton

/-! Absolute scalar-sigma-only four-leg contact coefficient in the
original complex τ source convention. All four Dirichlet kernels
carry the measured Δ=4 source normalization; the two linear τ and
two conjugate τ source legs carry the exact Cayley Jacobian.
The overall IIB coefficient is from D3 flux/Einstein-Hilbert units.
Additional graviton exchange and coincident-source local terms are
not included in this coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Disk.Four
open Complex Real AdS5CFT4.Moduli
open AdS5CFT4.Protected.Witten Witten.Contact.Four.Mellin
def originalScalarCoefficient (L G5 a b k:ℝ):ℝ:=
   (L^3/(16*π*G5))*(kernelMass 4 4)⁻¹^4*
      (normSq (invJac a b (base a b)))^2*
      (8*pairPolynomial 4 k*amplitude 4)
theorem actual_quantized_contact{gs α L G10 G5 b r:ℝ}
   (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hb:0<b)(hr:0<r)
   (N:ℕ)(a k:ℝ)
   (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
   (iib:16*π*G10=(2*π)^7*gs^2*α^4)
   (eh:EHZeroModeMatches L G10 G5):
   originalScalarCoefficient L G5 a b k=15*(N:ℝ)^2/(4*π^8*b^4)*(16-12*k):=by
  have H:=D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
  have K:L^3/(16*π*G5)=(N:ℝ)^2/(8*π^2):=by
    calc
      _=(π*L^3/(8*G5))/(2*π^2):=by field_simp [Real.pi_ne_zero,h5.ne'];ring
      _=_:=by rw [H];ring
  unfold originalScalarCoefficient
  rw [K,unit_dirichlet_prefactor,four_linear_legs a hb,absolute_stripped_polynomial]
  field_simp [Real.pi_ne_zero,hb.ne']
  ring
#print axioms actual_quantized_contact
end AdS5CFT4.Protected.Tau.Disk.Four
