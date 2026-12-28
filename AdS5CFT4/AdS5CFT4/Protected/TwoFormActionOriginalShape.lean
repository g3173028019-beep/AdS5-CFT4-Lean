import AdS5CFT4.Protected.TwoFormActionDiagonal
/-! Connect the checked quadratic M action to the original reduced
external-two-form metric and RR wedge density. Independent physical
input: normalizing the complex two-form as in the canonical G3
kinetic term, the external quadratic shape has relative RR wedge
coefficient +4i/L (compare Arutyunov–Frolov hep-th/9811106 v3,
section 4, eqs. 4.4–4.5 in radius-one orientation). The 4/L value
also agrees with the separately checked original linear G3 EOM.
The unsymmetrized RR wedge term and the real symmetric action
are related by an explicitly retained radial boundary derivative. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.Action
open Complex BoundaryPolarization
open scoped ComplexConjugate
def originalDensity(a c lam:ℝ)(B D:Coeff):ℂ:=
 -pair a 3 D D-(lam:ℂ)*pair a 2 B B+Complex.I*(c:ℂ)*wedge23 (fun I=>conj (B I)) D
theorem exact_original_shape{a:ℝ}(ha:a≠0)(c lam:ℝ)(B D:Coeff):
 originalDensity a c lam B D=quadratic a c lam B (Istar a D)-
 (c:ℂ)/2*(pair a 2 B (Istar a D)-pair a 2 (Istar a D) B):=by
 unfold originalDensity quadratic symPair
 rw [original_kinetic_sign ha,physical_wedge ha]
 ring
/-- The radial total derivative relating the two actions is kept
with its exact physical RR coefficient, rather than dropped. -/
theorem original_radial_shape{L:ℝ}(hL:0<L)(B:Profile)(x:Chart)(hx:0<x 4)(hB:regular B (x 4))(k:ℕ):
 originalDensity (aScale L x) (4/L) (eigenvalue k L) (radial B x) (d5 (radial B) x)=
 quadratic (aScale L x) (4/L) (eigenvalue k L) (radial B x) (massOp L (radial B) x)+
 Complex.I*((4/L:ℝ):ℂ)/2*deriv (fun t=>hermitianWedge (B t) (B t)) (x 4):=by
 rw [exact_original_shape (positive_a hL hx).ne']
 change quadratic (aScale L x) (4/L) (eigenvalue k L) (radial B x) (massOp L (radial B) x)-
  ((4/L:ℝ):ℂ)/2*(pair (aScale L x) 2 (radial B x) (massOp L (radial B) x)-
   pair (aScale L x) 2 (massOp L (radial B) x) (radial B x))=_
 rw [←pair_conjugate (aScale L x) 2 (radial B x) (massOp L (radial B) x),actual_green_boundary hL B B x hx hB hB]
 ring
/-- The measured physical first-order coefficient has a tree-level
D3 flux normalization, independent of a boundary operator fit. -/
theorem quantized_firstorder_coeff{gs α L G10 G5 r:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)
 (N k:ℕ)(quantized:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
 (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)(eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 externalKinetic L G10 k*(plusMass k L-minusMass k L)=
 (N:ℝ)^2/(4*Real.pi^2*(4:ℝ)^k*((k:ℝ)+1)):=by
 rw [physical_diagonal_coefficient hL h10 h5 eh]
 have A:=AdS5CFT4.Moduli.D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
 have E:L^3/(8*Real.pi*G5)=((N:ℝ)^2)/(4*Real.pi^2):=by
   field_simp [h5.ne',Real.pi_ne_zero] at A ⊢
   linear_combination A
 rw [show L^3/(8*Real.pi*G5*(4:ℝ)^k*((k:ℝ)+1))=
   (L^3/(8*Real.pi*G5))/((4:ℝ)^k*((k:ℝ)+1)) by rw [div_div];congr 1;ring,E,div_div]
 congr 1;ring
end AdS5CFT4.Protected.KK.ThreeForm.Action
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.exact_original_shape
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.original_radial_shape
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.quantized_firstorder_coeff
