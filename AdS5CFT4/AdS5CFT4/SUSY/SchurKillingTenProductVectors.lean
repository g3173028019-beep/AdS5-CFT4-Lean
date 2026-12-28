import AdS5CFT4.SUSY.SchurKillingScalarConst
import AdS5CFT4.SUSY.SchurKillingAdSVectors
/-! Physical ten-dimensional product Killing vector readout in
actual tangent directions. The two factor scalars are constant;
the direction-dependent bilinear is precisely the already checked
AdS5 or S5 Killing field. Distinct tensors and mixed seeds allowed.
A finite linear combination expands by genuine pair additivity.
No theorem asserting full quantum supersymmetry algebra. -/
noncomputable section
open Matrix BigOperators Real
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
open SpinBilinear
lemma pair_seed_upper(u v:V4)(T:SphereSpin.Mat6):
 pair (liftSeed u) (liftSeed v) T=pair u v (upper T):=by
 simp [pair,liftSeed,upper,Fintype.sum_sum_type,Matrix.submatrix_apply]
lemma bx_scale(z:ℂ)(x:Boundary)(a:V4):bx x (z • a)=z • bx x a:=by
 unfold bx
 simp only [Matrix.mulVec_smul,RCLike.real_smul_eq_coe_smul (K:=ℂ),
   smul_smul,Finset.smul_sum]
 apply Finset.sum_congr rfl;intro i hi
 rw [mul_comm (algebraMap ℝ ℂ (x i)) z]
lemma wave_scale(z:ℂ)(a b:V4)(x:Boundary)(r:ℝ):
 wave (z • a) (z • b) x r=z • wave a b x r:=by
 rw [wave,wave,bx_scale,←smul_add]
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_add,smul_smul]
 rw [mul_comm (algebraMap ℝ ℂ (r^(1/2:ℝ))) z,mul_comm (algebraMap ℝ ℂ (r^(-1/2:ℝ))) z]
lemma sphereSeed_scale(z:ℂ)(u:V4)(x:SphereSpin.Vec):
 sphereSeed (z • u) x=z • sphereSeed u x:=by
 ext i;rcases i with i|i<;>simp [sphereSeed,liftSeed]
def tensorWave(u a b:V4)(x:Boundary)(r:ℝ):V32:=left (tens u (wave a b x r))
/-- For an actual 10d AdS tangent γ, the sphere overlap is
constant and absorbs into the genuine AdS second Killing seed. -/
theorem physical_AdS_read(u v a b c d:V4)(x:Boundary)(r:ℝ)(i:Fin 5):
 (-Complex.I*pair (tensorWave u a b x r) (tensorWave v c d x r)
     (diracH10*GALower i)).re=
 realField a b ((pair u v (1:M)) • c) ((pair u v (1:M)) • d) x r i:=by
 rw [tensorWave,tensorWave,actual_AdS_product,realField,rawField,wave_scale]
 unfold aCurrent
 rw [pair_right_smul]
/-- Arbitrary actual sphere tangent Clifford direction, not just
the original chosen north tangent coordinate. -/
theorem actual_sphere_matrix(u v a b:V4)(T:M):
 pair (left (tens u a)) (left (tens v b)) (diracH10*oddS T)=
 (-Complex.I)*pair u v T*pair a b diracH:=by
 rw [diracH10,oddA,oddS,Matrix.fromBlocks_multiply,pair_left_block]
 simp only [zero_mul,add_zero,zero_add,mul_smul_comm]
 change pair (tens u a) (tens v b) ((-Complex.I) • (aK diracH*sK T))=_
 rw [aKsK_read,pair_smul,pair_kron]
 ring
/-- For the sphere tangent gamma at any real sphere point, the AdS
Dirac scalar is the coordinate-independent quantity already proved;
it absorbs into the second sphere seed and so gives a true rotation
of the actual S5 geometry, not a fictitious extra label. -/
theorem physical_Sphere_read(u v a b c d:V4)(x:Boundary){r:ℝ}(hr:0<r)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b)
 (hc:rGamma *ᵥ c=c)(hd:rGamma *ᵥ d= -d)
 (y w:Real6)(h:dotReal y w=0):
 (-Complex.I*pair (tensorWave u a b x r) (tensorWave v c d x r)
     (diracH10*oddS (upper (Complex.I • SphereSpin.c (realLift y) (realLift w))))).re=
 dotReal w (rotationField u ((-(pair a d diracH+pair b c diracH)) • v) y):=by
 rw [tensorWave,tensorWave,actual_sphere_matrix,constant_H_wave _ _ _ _ _ hr ha hb hc hd,
     ←pair_seed_upper,←physical_sphere_bilinear _ _ _ _ h,sphereSeed_scale]
 unfold sphereSeed
 rw [pair_right_smul]
 have E:(-Complex.I)*(-Complex.I)=(-1:ℂ):=by rw [neg_mul, mul_neg,neg_neg,Complex.I_mul_I]
 rw [←mul_assoc,←mul_assoc,E]
 apply congrArg Complex.re
 ring
/-- The physical product AdS covector inherits the full Killing
equation by actual scaling of the second KSE seed. -/
theorem product_AdS_killing(u v a b c d:V4)(x:Boundary){L r:ℝ}(hL:0<L)(hr:0<r)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b)
 (hc:rGamma *ᵥ c=c)(hd:rGamma *ᵥ d= -d)(i j:Fin 5):
 physicalCov a b ((pair u v (1:M)) • c) ((pair u v (1:M)) • d) x r i j+
 physicalCov a b ((pair u v (1:M)) • c) ((pair u v (1:M)) • d) x r j i=0:=by
 apply physical_killing _ _ _ _ x hL hr ha hb
 · rw [Matrix.mulVec_smul,hc]
 · rw [Matrix.mulVec_smul,hd,smul_neg]
#print axioms physical_AdS_read
#print axioms physical_Sphere_read
#print axioms product_AdS_killing
end AdS5CFT4.SUSY.IIBSpin
