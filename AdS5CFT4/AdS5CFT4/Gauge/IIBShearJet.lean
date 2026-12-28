import AdS5CFT4.Gauge.IIBShearPolarization
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Genuine Taylor coefficients before restriction to a black background
The independent directions are the first two sectional Weyl jets. This
polynomial is an exact finite Taylor family, not an assigned derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open Finset Polynomial
open scoped BigOperators Polynomial
variable {ι R S:Type*} [Fintype ι] [CommRing R] [CommRing S]
def mapW (f:R→+*S) (a:Weight ι R):Weight ι S := fun i j=>f (a i j)
theorem Q_map (f:R→+*S) (a b c d:Weight ι R):Q4 (mapW f a) (mapW f b) (mapW f c) (mapW f d)=f (Q4 a b c d):=by simp [Q4,mapW,map_ofNat]
theorem L_map (f:R→+*S) (a b:Weight ι R):L4 (mapW f a) (mapW f b)=f (L4 a b):=by simp [L4,Q_map]
theorem B_map (f:R→+*S) (a b c:Weight ι R):B4 (mapW f a) (mapW f b) (mapW f c)=f (B4 a b c):=by simp [B4,Q_map]
def curve (a b c:Weight ι R):Weight ι R[X] :=mapW (C:R→+*R[X]) a + (X:R[X]) • mapW C b + (X:R[X])^2 • mapW C c
def response (a b c:Weight ι R):R[X]:=Q4 (curve a b c) (curve a b c) (curve a b c) (curve a b c)
theorem original (a b c:Weight ι R) (t:R):(response a b c).eval t=diagInvariant (a+t • b+t^2 • c):=by
  rw [←diagonal4];change (evalRingHom t) (Q4 _ _ _ _)=_;rw [←Q_map]
  have E:mapW (evalRingHom t) (curve a b c)=a+t • b+t^2 • c:=by
    funext i j;simp [mapW,curve,Pi.smul_apply];ring
  rw [E]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1900000 in
theorem coefficients (a b c:Weight ι R):(response a b c).coeff 1=L4 a b ∧ (response a b c).coeff 2=L4 a c+B4 a b b:=by
  unfold response curve
  simp only [Qadd0,Qadd1,Qadd2,Qadd3,Qscale0,Qscale1,Qscale2,Qscale3,Q_map,coeff_add,
    coeff_X_mul,coeff_X_pow_mul',coeff_X_mul_zero,coeff_C]
  norm_num [L4,B4,coeff_X_mul,coeff_X_pow_mul',coeff_X_mul_zero,coeff_C] <;> ring
#print axioms coefficients
end AdS5CFT4.Gauge.IIBShear
