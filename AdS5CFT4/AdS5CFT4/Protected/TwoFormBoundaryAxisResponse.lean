import AdS5CFT4.Protected.TwoFormSourceChiralBoundary
import AdS5CFT4.Protected.TwoFormFreeFieldStrength
import AdS5CFT4.Protected.TwoFormBoundaryFalloff
import AdS5CFT4.Protected.TwoFormActionOriginalShape
import AdS5CFT4.Protected.TwoFormWickChirality
/-! Selected time-axis separated external two-form source response.
The original normalized Euclidean kernel has opposite chirality at
noncoincident points; on one physical polarization we connect its
actual coefficient with the independent Lorentzian canonical source
variation through the checked algebraic Wick map. The result is a
signed canonical readout in these explicit source conventions, not
an assumption about the entire renormalized Euclidean generating
functional or an arbitrary-coupling CFT descendant normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real Filter
open AdS5CFT4.Gauge.FreeVector
open AdS5CFT4.Protected.TwoFormFree
open scoped Topology
def axisPoint(t:ℝ):E4:=WithLp.toLp 2 (axis t)
lemma axis_displacement(t:ℝ):displacement (axisPoint t) 0=axis t:=by funext i;simp [displacement,axisPoint]
lemma axis_distance{t:ℝ}(ht:0<t):dist (axisPoint t) 0=t:=by
 have H:=radius_original (axisPoint t) 0
 rw [axis_displacement,axis_rSquare] at H
 nlinarith [dist_nonneg (x:=axisPoint t) (y:=(0:E4))]
lemma axis_nonzero{t:ℝ}(ht:0<t):axisPoint t≠0:=by
 intro H;have E:=axis_distance ht;rw [H,dist_self] at E;linarith
lemma axial_anti{t:ℝ}(ht:0<t):
 bdyAnti (axisPoint t) 0 0 1 0 1= -1 ∧ bdyAnti (axisPoint t) 0 0 1 2 3=0 ∧
 bdyAnti (axisPoint t) 0 2 3 0 1=0 ∧ bdyAnti (axisPoint t) 0 2 3 2 3=1:=by
 simp_rw [←anti_original,axis_displacement]
 unfold antisym4 invert4
 rw [axis_rSquare]
 norm_num [axis,AdS5CFT4.Gauge.delta]
 field_simp [ht.ne'] <;>ring
def responseCoefficient(k:ℕ)(t z:ℝ):ℝ:=(z^k)⁻¹*chiralLens k 1 z (axisPoint t) 0 0 1
theorem source_axis_response(k:ℕ){t:ℝ}(ht:0<t):
 Tendsto (responseCoefficient k t) (𝓝[>] (0:ℝ)) (𝓝 (-normC (k+2)/t^(2*(k+2)))) ∧
 Tendsto (fun z=>(z^k)⁻¹*chiralLens k 1 z (axisPoint t) 0 2 3) (𝓝[>] (0:ℝ)) (𝓝 (normC (k+2)/t^(2*(k+2)))):=by
 obtain ⟨A,B,C,D⟩:=axial_anti ht
 constructor
 · have H:=chiral_separated_response k 1 (axis_nonzero ht) 0 1
   unfold responseCoefficient
   simpa [A,B,axis_distance ht] using H
 · have H:=chiral_separated_response k 1 (axis_nonzero ht) 2 3
   simpa [C,D,axis_distance ht] using H
end AdS5CFT4.Protected.Witten.TwoFormSource
namespace AdS5CFT4.Protected.KK.ThreeForm.Action
open Complex BoundaryPolarization Wick
open AdS5CFT4.Protected.Witten.TwoFormSource
open scoped ComplexConjugate Topology
open Filter
lemma minus_scaled_sample(q:ℝ):chirMinus (scaleCoeff q sample)=scaleCoeff q (chirMinus sample):=by
 funext I;unfold chirMinus boundaryStar scaleCoeff;ring
/-- Measured signed Lorentzian variation when the response amplitude
is the actual separated-field coefficient, rather than a freely fitted constant. -/
theorem sample_canonical_linear(k:ℕ){z:ℝ}(hz:0<z)(q K:ℝ):
 -(K:ℂ)*(theta (lightData k z sample (scaleCoeff q sample)) (lightData k z sample sample)+
  deriv (fun t=>chiralCounter (line (lightData k z sample (scaleCoeff q sample)) (lightData k z sample sample) t)) 0)=
 (K*q:ℝ):=by
 rw [light_actual_boundary_pair k hz,minus_scaled_sample]
 unfold scaleCoeff
 have H1:hermitianWedge (chirPlus sample) (fun I=>(q:ℂ)*chirMinus sample I)=(q:ℂ)*hermitianWedge (chirPlus sample) (chirMinus sample):=by
   unfold hermitianWedge;rw [pair_right_scale]
 have H2:hermitianWedge (fun I=>(q:ℂ)*chirMinus sample I) (chirPlus sample)=(q:ℂ)*hermitianWedge (chirMinus sample) (chirPlus sample):=by
   unfold hermitianWedge;simp_rw [map_mul,Complex.conj_ofReal];rw [pair_left_scale]
 have R:hermitianWedge (chirMinus sample) (chirPlus sample)= -Complex.I/2:=by
   rw [←hermitian_flip (chirPlus sample) (chirMinus sample),opposite_sample_pair];norm_num [map_ofNat,Complex.conj_I]
 rw [H1,H2,opposite_sample_pair,R]
 rw [Complex.ofReal_mul]
 linear_combination -((K:ℂ)*(q:ℂ))*Complex.I_mul_I
/-- Original kinetic prefactor times the actual normalized separated
Euclidean field coefficient. The Lorentz chiral response pair yields
this signed readout under the declared Wick source convention. -/
def selectedReadout(L G10:ℝ)(k:ℕ)(t z:ℝ):ℝ:=
 externalKinetic L G10 k*(plusMass k L-minusMass k L)*responseCoefficient k t z
theorem quantized_axis_readout{gs α L G10 G5 r t:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)(ht:0<t)
 (N k:ℕ)(quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
 (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)(eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 Tendsto (selectedReadout L G10 k t) (𝓝[>] (0:ℝ))
 (𝓝 (-((N:ℝ)^2*((k:ℝ)+2))/( (4:ℝ)^(k+1)*Real.pi^4*t^(2*(k+2))))) :=by
 unfold selectedReadout
 rw [quantized_firstorder_coeff hg ha hL h10 h5 hr N k quantized iib eh]
 have H:=(source_axis_response k ht).1.const_mul ((N:ℝ)^2/(4*Real.pi^2*(4:ℝ)^k*((k:ℝ)+1)))
 have E:((N:ℝ)^2/(4*Real.pi^2*(4:ℝ)^k*((k:ℝ)+1)))*(-normC (k+2)/t^(2*(k+2)))=
  -((N:ℝ)^2*((k:ℝ)+2))/((4:ℝ)^(k+1)*Real.pi^4*t^(2*(k+2))):=by
   unfold normC
   push_cast;simp [pow_succ]
   field_simp [Real.pi_ne_zero,ht.ne',show ((k:ℝ)+1)≠0 by positivity,show (4:ℝ)^k≠0 by positivity] <;>ring
 rwa [E] at H
end AdS5CFT4.Protected.KK.ThreeForm.Action
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.source_axis_response
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.sample_canonical_linear
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.quantized_axis_readout
