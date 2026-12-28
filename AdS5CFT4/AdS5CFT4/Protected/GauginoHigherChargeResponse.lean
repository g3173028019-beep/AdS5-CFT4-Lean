import AdS5CFT4.Protected.GauginoMarkedTraceActual
import AdS5CFT4.Protected.IIBInternalScalarFlux
/-! The selected higher-charge free marked-trace seed with n ordinary
complex scalars and two distinct Weyl spins: exact fixed-charge large-N
measured response compared to the independently normalized light G3
branch. The CFT operator convention is explicitly twice the ordered
sum, with n scalar insertions rescaled by 2π/√N. This is not a claim
that this seed alone is the complete interacting short descendant. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeSpecies
open Real Complex Filter
open scoped Topology
def separatedMeasured(N n:ℕ)(r:ℝ):ℂ:=
 4*((2*(π:ℂ))^(2*n)/(N:ℂ)^n) * (1/(2*(π:ℂ)^2*(r:ℂ)^3))^2 *
 (1/(4*(π:ℂ)^2*(r:ℂ)^2))^n * actualCoefficient N n / (N:ℂ)^2
/-- Independent free canonical propagator factors and explicit word
rescaling, at nonzero separation and finite positive colour rank. -/
theorem actual_spacetime_scale(N n:ℕ)(hN:0<N)(r:ℝ)(hr:0<r):
 separatedMeasured N n r=normalizedScaled N n/(r:ℂ)^(2*(n+3)):=by
 unfold separatedMeasured normalizedScaled
 have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have R:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
 have M:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 simp only [div_pow,one_pow,mul_pow,←pow_mul]
 rw [show 2*(n+3)=n*2+6 by omega,pow_add (r:ℂ),pow_add (N:ℂ)]
 have E:(2:ℂ)^(2*n)=(4:ℂ)^n:=by rw [pow_mul];norm_num
 field_simp [P,R,M] <;>simp only [E,Nat.mul_comm n 2] <;>ring
/-- Measured actual colour norm plus restored propagators, not a
postulated planar coefficient. -/
theorem actual_free_limit(n:ℕ)(r:ℝ)(hr:0<r):
 Tendsto (fun N:ℕ=>separatedMeasured N n r) atTop (𝓝 (((n:ℂ)+1)/((π:ℂ)^4*(r:ℂ)^(2*(n+3))))) :=by
 have H:=(matching_scaled_coefficient n).div_const ((r:ℂ)^(2*(n+3)))
 apply (show Tendsto (fun N:ℕ=>normalizedScaled N n/(r:ℂ)^(2*(n+3))) atTop (𝓝 _) by simpa [div_div] using H).congr'
 filter_upwards [eventually_ge_atTop 1] with N hN
 exact (actual_spacetime_scale N n (by omega) r hr).symm
/-- The bulk and CFT planar coefficients are the same in the declared
normalizations, with the original independent D3 quantization input. -/
theorem selected_higher_bridge{gs α L G10 G5 q:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hq:0<q)
 (N n:ℕ)(hN:0<N)(quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) q=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)(eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)
 (r:ℝ)(hr:0<r):
 Tendsto (fun K:ℕ=>separatedMeasured K n r) atTop
 (𝓝 ((AdS5CFT4.Protected.KK.InternalTwo.boundaryCoefficient L G10 n/((N:ℝ)^2*r^(2*(n+3))):ℝ):ℂ)):=by
 rw [AdS5CFT4.Protected.KK.InternalTwo.quantized_boundary_coefficient hg ha hL h10 h5 hq N n quantized iib eh]
 have M:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have E:(((n:ℝ)+1)*(N:ℝ)^2/π^4/((N:ℝ)^2*r^(2*(n+3))))=((n:ℝ)+1)/(π^4*r^(2*(n+3))):=by
   field_simp [M,hr.ne',Real.pi_ne_zero] <;>ring
 rw [E];push_cast
 exact actual_free_limit n r hr
end AdS5CFT4.Protected.Gaugino.ThreeSpecies
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.actual_free_limit
#print axioms AdS5CFT4.Protected.Gaugino.ThreeSpecies.selected_higher_bridge
