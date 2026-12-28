import AdS5CFT4.Protected.IIBInternalScalarFlux
import AdS5CFT4.Protected.GauginoSUFree
import AdS5CFT4.Protected.GauginoThreeFormFrame
import AdS5CFT4.Protected.IIBInternalSelectedDimension
/-! Selected k=1 complex G3 ↔ free E^{00} scalar seed: exact angular
polarization, radial dimension, and two independently normalized
separated two-point coefficients. The tree bulk result N² differs from
the actual free SU(N) colour trace by −1, not a proof of the loop
correction or the complete interacting descendant. Canonical G3 and
B=L²φω are independent action/source conventions. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino
open AdS5CFT4.Protected.KK.InternalTwo AdS5CFT4.Gauge.Anomaly
open AdS5CFT4.Protected.Witten
open Real Complex Filter
open scoped Topology
def displacement(x y:E4):Fin 4→ℝ:=fun i=>x i-y i
lemma actual_radius(x y:E4):radiusSq (displacement x y)=dist x y^2:=by
 rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2 (fun _:Fin 4=>ℝ)]
 unfold radiusSq displacement
 apply Finset.sum_congr rfl;intro i _
 rw [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
def freeCoefficient(N:ℕ):ℝ:=((N:ℝ)^2-1)/π^4
theorem physical_free_highest(N:ℕ)(hN:0<N)(x y:E4)(hxy:x≠y):
 EBra (adjointDim N) 0 0 (transfer (adjointDim N) (propagator (displacement x y)) 0 0)=
 ((freeCoefficient N/(dist x y)^6:ℝ):ℂ) • (1:F (adjointDim N)):=by
 have H:0<radiusSq (displacement x y):=by rw [actual_radius];exact sq_pos_of_pos (dist_pos.mpr hxy)
 rw [highest_norm N hN _ H,actual_radius]
 congr 1
 unfold freeCoefficient
 push_cast
 ring
theorem selected_color_difference{gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)(N:ℕ)
 (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)(eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 boundaryCoefficient L G10 0-freeCoefficient N=1/π^4:=by
 rw [quantized_boundary_coefficient hg ha hL h10 h5 hr N 0 quantized iib eh]
 unfold freeCoefficient
 push_cast;ring
theorem selected_tree_response{gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)(N:ℕ)
 (quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)(eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)
 (x y:E4)(hxy:x≠y):
 Tendsto (fun z:ℝ=>L^3*kineticCoeff L G10 0*flux 3 z (dist x y^2)) (𝓝[>] (0:ℝ))
 (𝓝 ((N:ℝ)^2/(π^4*(dist x y)^6))):=by
 have H:=complex_scalar_response L G10 0 x y hxy
 rw [quantized_boundary_coefficient hg ha hL h10 h5 hr N 0 quantized iib eh] at H
 norm_num [Real.rpow_natCast,div_div] at H
 exact H
end AdS5CFT4.Protected.Gaugino
#print axioms AdS5CFT4.Protected.Gaugino.physical_free_highest
#print axioms AdS5CFT4.Protected.Gaugino.selected_color_difference
#print axioms AdS5CFT4.Protected.Gaugino.selected_tree_response
