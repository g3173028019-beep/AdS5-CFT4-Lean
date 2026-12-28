import AdS5CFT4.Protected.TauSigmaMetric
import AdS5CFT4.Protected.TauScalarSpectrum
import AdS5CFT4.Protected.IIBExternalHarmonicNorm
import AdS5CFT4.Protected.ScalarBoundaryFlux
import AdS5CFT4.Moduli.D3Newton
/-! Absolute two-derivative bulk axiodilaton two-point response.
Input sigma action has real kinetic convention −K/2 (dδa²+dδb²).
The selected angular norm and genuine D3 flux fix K, not an
adjusted boundary normalization. For k>0 use the paired complex
harmonic Hermitian measure; k=0 is the literal real constant mode. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open KK.ThreeForm Real Filter
open scoped Topology
def tauKinetic(L G10 b:ℝ)(k:ℕ):ℝ:=
 L^5*externalAngularNorm k/(16*π*G10*b^2)
theorem positive_kinetic{L G10 b:ℝ}(hL:0<L)(h10:0<G10)(hb:0<b)(k:ℕ):
 0<tauKinetic L G10 b k:=by
 unfold tauKinetic;rw [external_measured_norm];positivity
theorem reduced_kinetic{L G10 G5 b:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)(hb:0<b)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)(k:ℕ):
 tauKinetic L G10 b k=1/(8*π*G5*b^2*(4:ℝ)^k*((k:ℝ)+1)*(k+2)):=by
 have H: G5=G10/(π^3*L^5):=(AdS5CFT4.Moduli.EHZeroMode_iff_newton hL h10 h5).mp eh
 unfold tauKinetic
 rw [external_measured_norm,H]
 field_simp [h10.ne',hL.ne',hb.ne',Real.pi_ne_zero,show (4:ℝ)^k≠0 by positivity,show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity] <;>ring
def scalarResponseCoefficient(L G10 b:ℝ)(k:ℕ):ℝ:=
 L^3*tauKinetic L G10 b k*(2*((k:ℝ)+4)-4)*(((k:ℝ)+3)*((k:ℝ)+2)/π^2)
theorem quantized_scalar_response{gs α L G10 G5 b r:ℝ}
 (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hb:0<b)(hr:0<r)(N k:ℕ)
 (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 scalarResponseCoefficient L G10 b k=
 (N:ℝ)^2*((k:ℝ)+2)*((k:ℝ)+3)/(2*π^4*b^2*(4:ℝ)^k*((k:ℝ)+1)):=by
 have H:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
 have E:L^3/(4*π^3*G5)=(N:ℝ)^2/(2*π^4):=by
   calc _=(2/π^4)*(π*L^3/(8*G5)):=by field_simp [Real.pi_ne_zero,h5.ne'] <;>ring
        _=_:=by rw [H];ring
 unfold scalarResponseCoefficient
 rw [reduced_kinetic hL h10 h5 hb eh]
 calc
  _=(L^3/(4*π^3*G5))*(((k:ℝ)+2)*((k:ℝ)+3)/(b^2*(4:ℝ)^k*((k:ℝ)+1))):=by
    field_simp [Real.pi_ne_zero,h5.ne',hb.ne',show (4:ℝ)^k≠0 by positivity,show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity] <;>ring
  _=_:=by rw [E];field_simp [Real.pi_ne_zero,hb.ne',show (4:ℝ)^k≠0 by positivity,show (k:ℝ)+1≠0 by positivity] <;>ring
theorem scalar_separated_response(L G10 b:ℝ)(k:ℕ)(x y:AdS5CFT4.Protected.Witten.E4)(hxy:x≠y):
 Tendsto (fun z:ℝ=>L^3*tauKinetic L G10 b k*AdS5CFT4.Protected.Witten.flux ((k:ℝ)+4) z (dist x y^2))
 (𝓝[>] (0:ℝ)) (𝓝 (scalarResponseCoefficient L G10 b k/(dist x y)^(2*((k:ℝ)+4)))):=by
 have H:=AdS5CFT4.Protected.Witten.separated_two_point (d:=(k:ℝ)+4) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) hxy
 convert H.const_mul (L^3*tauKinetic L G10 b k) using 2
 unfold scalarResponseCoefficient
 ring
theorem marginal_real_coefficient{gs α L G10 G5 b r:ℝ}
 (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hb:0<b)(hr:0<r)(N:ℕ)
 (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 scalarResponseCoefficient L G10 b 0=3*(N:ℝ)^2/(π^4*b^2):=by
 rw [quantized_scalar_response hg ha hL h10 h5 hb hr N 0 quantized iib eh]
 norm_num;ring
/-- Independent real axion/dilaton sources have equal, diagonal
tree response. Complex τ derivatives are (∂a∓i∂b)/2. -/
def tauComplexPair(C:ℝ):ℂ:=((C:ℂ)+(-Complex.I)*Complex.I*(C:ℂ))/4
def tauSamePair(C:ℝ):ℂ:=((C:ℂ)+(-Complex.I)^2*(C:ℂ))/4
theorem complex_conversion(C:ℝ):tauComplexPair C=(C:ℂ)/2 ∧ tauSamePair C=0:=by
 unfold tauComplexPair tauSamePair
 constructor <;>ring_nf <;>simp [Complex.I_sq] <;>ring
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.quantized_scalar_response
#print axioms AdS5CFT4.Protected.Tau.scalar_separated_response
#print axioms AdS5CFT4.Protected.Tau.marginal_real_coefficient
#print axioms AdS5CFT4.Protected.Tau.complex_conversion
