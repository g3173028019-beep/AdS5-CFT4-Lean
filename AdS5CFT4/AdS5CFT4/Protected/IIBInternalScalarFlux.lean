import AdS5CFT4.Protected.IIBInternalHarmonicNorm
import AdS5CFT4.Protected.IIBInternalKineticSplit
import AdS5CFT4.Protected.ScalarBoundaryFlux
import AdS5CFT4.Moduli.D3Newton
/-! Absolute separated scalar response of the selected light complex G3
harmonic under an independently specified canonical IIB kinetic action.
For constant axion-dilaton the canonically normalized complex G has
kinetic density −|G3|²/(32πG10), where |G3|² is the increasing-slot norm
(equivalent to 1/3! of the full contraction). With the dimensionless
field convention B=L²φ ω_n, the internal two inverse metrics and volume
fix the coefficient, not a fitted CFT normalization. The 5d complex
scalar action Q|∂φ|² yields Q times the source-response mixed derivative.
The identification of this source with the interacting canonically
normalized descendant remains distinct from this tree-level result.
Reference: arXiv:hep-th/0412043, equations (2.1)–(2.2), with G/(Imτ)^½. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTwo
open MeasureTheory Real Filter
open scoped Topology
def angularRadiusNorm(L:ℝ)(n:ℕ):ℝ:=
 ∫s:RoundFive.S,(L^5/(L^2)^2)*modeNorm n (sphereCart s) ∂RoundFive.angular
theorem radius_measured(L:ℝ)(hL:0<L)(n:ℕ):angularRadiusNorm L n=
 8*π^3*L/((n:ℝ)+1)/(n+2):=by
 unfold angularRadiusNorm
 rw [integral_const_mul]
 change (L^5/(L^2)^2)*sourceNorm n=_
 rw [angular_measured_norm]
 field_simp [hL.ne'] <;>ring
/-- Independent canonical kinetic prefactor and B=L² φ ω_n scaling. -/
def kineticCoeff(L G10:ℝ)(n:ℕ):ℝ:=L^4*angularRadiusNorm L n/(32*π*G10)
theorem kinetic_reduced{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)(n:ℕ):
 kineticCoeff L G10 n=1/(4*π*G5*((n:ℝ)+1)*(n+2)):=by
 have H: G5=G10/(π^3*L^5):=(AdS5CFT4.Moduli.EHZeroMode_iff_newton hL h10 h5).mp eh
 rw [H,kineticCoeff,radius_measured L hL]
 field_simp [h10.ne',hL.ne',Real.pi_ne_zero,show ((n:ℝ)+1)≠0 by positivity,show ((n:ℝ)+2)≠0 by positivity] <;>ring
def unitBoundaryCoefficient(n:ℕ):ℝ:=
 (2*((n:ℝ)+3)-4)*((((n:ℝ)+3)-1)*(((n:ℝ)+3)-2)/π^2)
def boundaryCoefficient(L G10:ℝ)(n:ℕ):ℝ:= L^3*kineticCoeff L G10 n*unitBoundaryCoefficient n
theorem geometric_boundary_coefficient{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)(n:ℕ):
 boundaryCoefficient L G10 n=((n:ℝ)+1)*L^3/(2*π^3*G5):=by
 unfold boundaryCoefficient unitBoundaryCoefficient
 rw [kinetic_reduced hL h10 h5 eh]
 field_simp [h5.ne',Real.pi_ne_zero,show ((n:ℝ)+1)≠0 by positivity,show ((n:ℝ)+2)≠0 by positivity] <;>ring
/-- Direct absolute tree prefactor from independent quantized D3 five-form,
metric reduction and original harmonic measure. -/
theorem quantized_boundary_coefficient{gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)
 (h10:0<G10)(h5:0<G5)(hr:0<r)(N n:ℕ)
 (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 boundaryCoefficient L G10 n=((n:ℝ)+1)*(N:ℝ)^2/π^4:=by
 rw [geometric_boundary_coefficient hL h10 h5 eh]
 have H:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
 have E:L^3/(2*π^3*G5)=(N:ℝ)^2/π^4:=by
   calc _=(4/π^4)*(π*L^3/(8*G5)):=by field_simp [Real.pi_ne_zero,h5.ne'] <;>ring
        _=_:=by rw [H];ring
 rw [mul_div_assoc, E, ←mul_div_assoc]
/-- Actual radial flux with the preceding geometric kinetic coefficient. -/
theorem complex_scalar_response(L G10:ℝ)(n:ℕ)(x y:AdS5CFT4.Protected.Witten.E4)(hxy:x≠y):
 Tendsto (fun z:ℝ=>L^3*kineticCoeff L G10 n*AdS5CFT4.Protected.Witten.flux ((n:ℝ)+3) z (dist x y^2))
   (𝓝[>] (0:ℝ)) (𝓝 (boundaryCoefficient L G10 n/(dist x y)^(2*((n:ℝ)+3)))):=by
 have hd:(2:ℝ)<(n:ℝ)+3:=by
   have hn:0≤(n:ℝ):=by positivity
   linarith
 have H:=AdS5CFT4.Protected.Witten.separated_two_point (d:=(n:ℝ)+3) (x:=x) (y:=y) hd hxy
 have A:=H.const_mul (L^3*kineticCoeff L G10 n)
 unfold boundaryCoefficient unitBoundaryCoefficient
 simpa only [mul_div_assoc] using A
end AdS5CFT4.Protected.KK.InternalTwo
#print axioms AdS5CFT4.Protected.KK.InternalTwo.radius_measured
#print axioms AdS5CFT4.Protected.KK.InternalTwo.quantized_boundary_coefficient
#print axioms AdS5CFT4.Protected.KK.InternalTwo.complex_scalar_response
