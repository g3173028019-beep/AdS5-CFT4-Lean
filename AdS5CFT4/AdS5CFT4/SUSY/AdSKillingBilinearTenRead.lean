import AdS5CFT4.SUSY.AdSKillingBilinearMixedCoordinates
/-! Same polarizations for actual product ten-dimensional IIB
spinors and original physical γ/H pairing. Retain the actual sphere
overlap and sphere tangent current; this is not an asserted full
supersymmetry algebra or a change of source normalization. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
open SpinBilinear
def sphereOverlap(u v:V4):ℂ:=pair u v (1:M)
def tenAdSCoord(L:ℝ)(u v a b c d:V4)(x:Boundary)(z:ℝ)(j:Fin 5):ℝ:=
 (z/L)*η j*(-Complex.I*pair (tensorWave u a b x z) (tensorWave v c d x z)
    (diracH10*GALower j)).re
lemma tenAdS_coord_read(L:ℝ)(u v a b c d:V4)(x:Boundary)(z:ℝ)(j:Fin 5):
 tenAdSCoord L u v a b c d x z j=
 (-Complex.I*coordBilinear L a b (sphereOverlap u v • c) (sphereOverlap u v • d) x z j).re:=by
 unfold tenAdSCoord sphereOverlap
 rw [physical_AdS_read,←physical_coordinate_read]
 rfl
theorem ten_P {L z:ℝ}(hL:0<L)(hz:0<z)(u v b d:V4)(x:Boundary)
 (hb:rGamma *ᵥ b= -b)(hd:rGamma *ᵥ d= -d)(j:Fin 5):
 tenAdSCoord L u v 0 b 0 d x z j=
 (-Complex.I*∑i:Fin 4,seedPcoef L b (sphereOverlap u v • d) i*(translation i j:ℂ)).re:=by
 rw [tenAdS_coord_read,smul_zero,poincare_bilinear hL hz x _ _ hb]
 rw [Matrix.mulVec_smul,hd,smul_neg]
theorem ten_K {L z:ℝ}(hL:0<L)(hz:0<z)(u v a c:V4)(x:Boundary)
 (ha:rGamma *ᵥ a=a)(hc:rGamma *ᵥ c=c)(j:Fin 5):
 tenAdSCoord L u v a 0 c 0 x z j=
 (Complex.I*∑i:Fin 4,seedPcoef L a (sphereOverlap u v • c) i*(special i (point x z) j:ℂ)).re:=by
 rw [tenAdS_coord_read,smul_zero,conformal_bilinear hL hz x _ _ ha]
 · rw [mul_neg,neg_mul,neg_neg]
 · rw [Matrix.mulVec_smul,hc]
theorem ten_mixed {L z:ℝ}(hL:0<L)(hz:0<z)(u v a d:V4)(x:Boundary)
 (ha:rGamma *ᵥ a=a)(hd:rGamma *ᵥ d= -d)(j:Fin 5):
 tenAdSCoord L u v a 0 0 d x z j=
 (-Complex.I*(mixedD L a (sphereOverlap u v • d)*(dilatation x z j:ℂ)+
    ∑i:Fin 4,∑k:Fin 4,mixedL L a (sphereOverlap u v • d) i k*(lorentz i k (point x z) j:ℂ))).re:=by
 rw [tenAdS_coord_read,smul_zero,mixed_bilinear hL hz x _ _ ha]
 rw [Matrix.mulVec_smul,hd,smul_neg]
def tenSphereTangent(u v a b c d:V4)(x:Boundary)(z:ℝ)(y w:Real6):ℝ:=
 (-Complex.I*pair (tensorWave u a b x z) (tensorWave v c d x z)
  (diracH10*oddS (upper (Complex.I • SphereSpin.c (realLift y) (realLift w))))).re
theorem ten_P_sphere_zero {z:ℝ}(hz:0<z)(u v b d:V4)(x:Boundary)
 (hb:rGamma *ᵥ b= -b)(hd:rGamma *ᵥ d= -d)(y w:Real6)(h:dotReal y w=0):
 tenSphereTangent u v 0 b 0 d x z y w=0:=by
 unfold tenSphereTangent
 rw [physical_Sphere_read u v 0 b 0 d x hz (by simp) hb (by simp) hd y w h]
 simp [pair,rotationField,dotReal,sphereCoeffs,liftSeed]
theorem ten_K_sphere_zero {z:ℝ}(hz:0<z)(u v a c:V4)(x:Boundary)
 (ha:rGamma *ᵥ a=a)(hc:rGamma *ᵥ c=c)(y w:Real6)(h:dotReal y w=0):
 tenSphereTangent u v a 0 c 0 x z y w=0:=by
 unfold tenSphereTangent
 rw [physical_Sphere_read u v a 0 c 0 x hz ha (by simp) hc (by simp) y w h]
 simp [pair,rotationField,dotReal,sphereCoeffs,liftSeed]
theorem ten_mixed_sphere {z:ℝ}(hz:0<z)(u v a d:V4)(x:Boundary)
 (ha:rGamma *ᵥ a=a)(hd:rGamma *ᵥ d= -d)(y w:Real6)(h:dotReal y w=0):
 tenSphereTangent u v a 0 0 d x z y w=
 dotReal w (rotationField u ((-scalarPair a d) • v) y):=by
 unfold tenSphereTangent
 rw [physical_Sphere_read u v a 0 0 d x hz ha (by simp) (by simp) hd y w h]
 have E:pair (0:V4) (0:V4) diracH=0:=by simp [pair]
 rw [E,add_zero,scalarPair]
#print axioms tenAdS_coord_read
#print axioms ten_P
#print axioms ten_K
#print axioms ten_mixed
#print axioms ten_P_sphere_zero
#print axioms ten_K_sphere_zero
#print axioms ten_mixed_sphere
end AdS5CFT4.SUSY.IIBSpin.Kosmann
