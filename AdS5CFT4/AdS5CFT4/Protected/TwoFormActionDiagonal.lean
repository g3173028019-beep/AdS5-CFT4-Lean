import AdS5CFT4.Protected.TwoFormActionRadial
import AdS5CFT4.Protected.IIBExternalHarmonicNorm
/-! Exact auxiliary-field diagonalization of the quadratic action
with the actual metric Hermitian pair and M=i*d. The original
kinetic coefficient was independently measured. The RR coefficient
is the one in the original linearized IIB mass polynomial; a
symmetrized real quadratic action with that Euler operator is
specified here, not fitted from a CFT normalization. Terms which
normally vanish after integration by parts are retained explicitly
as radial boundary derivatives. No full nonlinear IIB action claimed. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.Action
open Complex BoundaryPolarization
open scoped ComplexConjugate
def addCoeff(B C:Coeff):Coeff:=fun I=>B I+C I
def scaleCoeff(c:ℂ)(B:Coeff):Coeff:=fun I=>c*B I
def symPair(a:ℝ)(B C:Coeff):ℂ:=(pair a 2 B C+pair a 2 C B)/2
def quadratic(a c lam:ℝ)(B MB:Coeff):ℂ:=pair a 2 MB MB-(c:ℂ)*symPair a B MB-(lam:ℂ)*pair a 2 B B
def auxiliary(a c lam:ℝ)(B MB A:Coeff):ℂ:=
 pair a 2 A MB+pair a 2 MB A-pair a 2 A A-(c:ℂ)*symPair a B MB-(lam:ℂ)*pair a 2 B B
def firstOrder(a m:ℝ)(B MB:Coeff):ℂ:=symPair a B MB-(m:ℂ)*pair a 2 B B
def greenPair(a:ℝ)(U MU V MV:Coeff):ℂ:=pair a 2 U MV-pair a 2 MU V
def crossBoundary(a:ℝ)(U MU V MV:Coeff):ℂ:=
 (greenPair a U MU V MV+conj (greenPair a U MU V MV))/2
lemma subCoeff(B C:Coeff):(fun I=>B I-C I)=addCoeff B (scaleCoeff (-1) C):=by funext I;unfold addCoeff scaleCoeff;ring
theorem auxiliary_complete(a c lam:ℝ)(B MB A:Coeff):
 auxiliary a c lam B MB A=quadratic a c lam B MB-pair a 2 (fun I=>A I-MB I) (fun I=>A I-MB I):=by
 rw [subCoeff]
 unfold auxiliary quadratic addCoeff scaleCoeff
 simp_rw [pair_add_left,pair_add_right,pair_scale_left,pair_scale_right]
 simp;ring
/-- Exact original auxiliary action split, with all off-diagonal
first-order terms retained as the real Green boundary pairing. -/
theorem diagonalize(a mp mm:ℝ)(U MU V MV:Coeff):
 auxiliary a (mp+mm) (-mp*mm) (addCoeff U V) (addCoeff MU MV)
  (addCoeff (scaleCoeff mp U) (scaleCoeff mm V))=
 ((mp-mm:ℝ):ℂ)*(firstOrder a mp U MU-firstOrder a mm V MV+crossBoundary a U MU V MV):=by
 unfold auxiliary addCoeff scaleCoeff firstOrder crossBoundary greenPair symPair
 simp only [pair_add_left,pair_add_right,pair_scale_left,pair_scale_right,map_add,map_sub,pair_conjugate,Complex.conj_ofReal]
 push_cast
 simp
 ring
/-- The computed signed masses, not arbitrary matching fit parameters. -/
def plusMass(k:ℕ)(L:ℝ):ℝ:=((k:ℝ)+4)/L
def minusMass(k:ℕ)(L:ℝ):ℝ:= -(k:ℝ)/L
theorem roots_sum_mul{L:ℝ}(hL:0<L)(k:ℕ):
 plusMass k L+minusMass k L=4/L ∧ plusMass k L*minusMass k L= -eigenvalue k L:=by
 unfold plusMass minusMass eigenvalue
 constructor <;>field_simp [hL.ne'] <;>ring
lemma root_gap{L:ℝ}(hL:0<L)(k:ℕ):plusMass k L-minusMass k L=(2*(k:ℝ)+4)/L:=by
 unfold plusMass minusMass;field_simp [hL.ne'];ring
theorem physical_diagonal_coefficient{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5)(k:ℕ):
 externalKinetic L G10 k*(plusMass k L-minusMass k L)=
 L^3/(8*Real.pi*G5*(4:ℝ)^k*((k:ℝ)+1)):=by
 rw [external_kinetic_coefficient hL h10 h5 eh,root_gap hL]
 field_simp [h5.ne',hL.ne',Real.pi_ne_zero,show (4:ℝ)^k≠0 by positivity,show ((k:ℝ)+1)≠0 by positivity,show ((k:ℝ)+2)≠0 by positivity] <;>ring
theorem signed_action_prefactor_positive{L G10:ℝ}(hL:0<L)(h10:0<G10)(k:ℕ):
 0<externalKinetic L G10 k*(plusMass k L-minusMass k L):=by
 exact mul_pos (external_kinetic_positive hL h10 k) (by rw [root_gap hL];positivity)
/-- The diagonalization's leftover is exactly the real radial total
 derivative from the original M Green identity. Its boundary value
cannot be discarded when assessing sources. -/
theorem actual_cross_boundary{L:ℝ}(hL:0<L)(U V:Profile)(x:Chart)(hx:0<x 4)(hU:regular U (x 4))(hV:regular V (x 4)):
 greenPair (aScale L x) (radial U x) (massOp L (radial U) x) (radial V x) (massOp L (radial V) x)=
 -Complex.I*deriv (fun t=>hermitianWedge (U t) (V t)) (x 4):=by
 unfold greenPair
 rw [←pair_conjugate (aScale L x) 2 (radial V x) (massOp L (radial U) x)]
 exact actual_green_boundary hL U V x hx hU hV
end AdS5CFT4.Protected.KK.ThreeForm.Action
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.diagonalize
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.physical_diagonal_coefficient
#print axioms AdS5CFT4.Protected.KK.ThreeForm.Action.actual_cross_boundary
