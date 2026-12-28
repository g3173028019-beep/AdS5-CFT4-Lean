import AdS5CFT4.Protected.RS5BoundaryVariation
import AdS5CFT4.Protected.RS5BoundaryDistribution
import AdS5CFT4.Moduli.D3Newton

/-! Boundary first-order normalization in an explicitly canonical
5d kinetic-source convention. The independent ten-dimensional IIB
fermion quadratic reduction coefficient can be supplied as
K_RS=L³/(16πG5) times a dimensionless field/source normalization k.
We do NOT assume k=1 for a particular published interacting SYM
Noether current without independently identifying the boundary
source. The separated nonlocal coefficient is K_RS × 8/π², unlike a
scalar Δ-dependent second-order prefactor. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.Moduli Real
lemma actual_frame_cross_weight{z:ℝ}(hz:0<z):z^(-4:ℝ)*z^(1/2:ℝ)*z^(7/2:ℝ)=1:=by
  rw [←Real.rpow_add hz,←Real.rpow_add hz]
  norm_num
/-- Source-coefficient magnitude in the explicitly fixed first-order
kinetic normalization; sign of W and independent bar-spinor
convention is not identified with a positivity convention. -/
def responseCoefficient(L G5 k:ℝ):ℝ:=k*(L^3/(16*π*G5))*Source.normalizer
theorem quantized_canonical_response{gs α L G10 G5 r:ℝ}
   (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)
   (N:ℕ)(k:ℝ)
   (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
   (iib:16*π*G10=(2*π)^7*gs^2*α^4)
   (eh:EHZeroModeMatches L G10 G5):
   responseCoefficient L G5 k=k*(N:ℝ)^2/π^4:=by
  have H:=D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
  have K:L^3/(16*π*G5)=(N:ℝ)^2/(8*π^2):=by
    calc _=(π*L^3/(8*G5))/(2*π^2):=by field_simp [Real.pi_ne_zero,h5.ne'];ring
         _=_:=by rw [H];ring
  unfold responseCoefficient Source.normalizer
  rw [K];field_simp [Real.pi_ne_zero] <;>ring
#print axioms actual_frame_cross_weight
#print axioms quantized_canonical_response
end AdS5CFT4.Protected.RS5
