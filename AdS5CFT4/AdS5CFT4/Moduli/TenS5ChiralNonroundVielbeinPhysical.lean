import AdS5CFT4.Moduli.TenS5ChiralNonroundVielbeinPath
import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralPhysical
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundVielbein
open Matrix Finset Real AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram (AData alpha beta)
open AdS5CFT4.Moduli.ChiralNonroundKinetic (ThreeR dressed rawRad zSq normP)
open AdS5CFT4.Moduli.ChiralNonroundGeneralJet (dPath Δpath Δ0 z0 cPath actual_cPath_read q)
open AdS5CFT4.Moduli.ChiralNonroundGeneralMetric (M5 Frame amb shape χvel Tvel pureRead actual_pureRead)
open AdS5CFT4.Moduli.ChiralNonroundGeneralPhysical
open AdS5CFT4.Moduli.ChiralNonroundGeneralEH (ehMix)
open AdS5CFT4.Moduli.ChiralNonroundGeneralProjection (proj density prR prB strainR strainB)
open AdS5CFT4.Gauge.KKNonAbelian (qWarp tangentQ)
open AdS5CFT4.Moduli.ScalarKineticEinstein (rrVec)
open scoped BigOperators Matrix
/-- True general vielbein T=D^T D, primitive internal inverse and
warp in local oriented auxiliary Euclidean frame. -/
lemma actual_delta(D:M6)(y:Vec):qWarp (Dᵀ*D) y=zSq (D*ᵥy):=by unfold qWarp zSq;rw [←Matrix.mulVec_mulVec];exact Matrix.dotProduct_transpose_mulVec D y (D*ᵥy)
lemma actual_Q(D:M6)(y:Vec):tangentQ (Dᵀ*D) y=Dᵀ*normP (D*ᵥy)*D:=by
 have E:Dᵀ*vecMulVec (D*ᵥy) (D*ᵥy)*D=vecMulVec ((Dᵀ*D)*ᵥy) ((Dᵀ*D)*ᵥy):=by rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,←Matrix.mulVec_transpose,Matrix.mulVec_mulVec]
 unfold tangentQ normP;rw [actual_delta];simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one];rw [E]
lemma actual_metric_congr(D B:M6)(hn:D.det≠0):D*((B*D)ᵀ*(B*D))⁻¹*Dᵀ=(Bᵀ*B)⁻¹:=by
 have H:(B*D)ᵀ*(B*D)=Dᵀ*(Bᵀ*B)*D:=by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
 have ht:(Dᵀ).det≠0:=by rw [Matrix.det_transpose];exact hn
 rw [H,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
 calc _=(D*D⁻¹)*(Bᵀ*B)⁻¹*((Dᵀ)⁻¹*Dᵀ):=by simp only [Matrix.mul_assoc]
      _=_:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),one_mul,mul_one]
/-- Original BHS SL6 lower scalar block transformed from diagonal
symmetric frame by standard SL6 covariance. D acts on auxiliary
SO6 left, z=Dy and covariant angular form D^-1 ω(z) D^-T. -/
def Cform(D:M6)(F:ThreeR)(y:Vec):M6:=(zSq (D*ᵥy))⁻¹•(D⁻¹*rawRad F (D*ᵥy)*(Dᵀ)⁻¹)
lemma actual_Ccongr(D B:M6)(hn:D.det≠0)(F:ThreeR)(y:Vec):D*Cform (B*D) F y*Dᵀ=Cform B F (D*ᵥy):=by
 have ht:(Dᵀ).det≠0:=by rw [Matrix.det_transpose];exact hn
 unfold Cform
 rw [←Matrix.mulVec_mulVec,Matrix.mul_inv_rev,Matrix.transpose_mul,Matrix.mul_inv_rev,Matrix.mul_smul,Matrix.smul_mul]
 have M:D*(D⁻¹*B⁻¹*rawRad F (B*ᵥ(D*ᵥy))*((Bᵀ)⁻¹*(Dᵀ)⁻¹))*Dᵀ=B⁻¹*rawRad F (B*ᵥ(D*ᵥy))*(Bᵀ)⁻¹:=by
   calc _=(D*D⁻¹)*B⁻¹*rawRad F (B*ᵥ(D*ᵥy))*(Bᵀ)⁻¹*((Dᵀ)⁻¹*Dᵀ):=by simp only [Matrix.mul_assoc]
        _=_:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),one_mul,mul_one]
 rw [M]
/-- BHS upper coset chiral inverse shape, tensorial D^T S(z) D
from actual prior diagonal read; standard SL6 covariance input. -/
def invShape(D:M6)(A:AData)(y:Vec):M6:=(1/2:ℝ)•(Dᵀ*amb A (D*ᵥy)*D)
lemma actual_shape_congr(D B:M6)(hn:D.det≠0)(A:AData)(y:Vec):
 (Dᵀ)⁻¹*invShape (B*D) A y*D⁻¹=invShape B A (D*ᵥy):=by
 have ht:(Dᵀ).det≠0:=by rw [Matrix.det_transpose];exact hn
 unfold invShape;rw [←Matrix.mulVec_mulVec,Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul]
 have M:(Dᵀ)⁻¹*(Dᵀ*Bᵀ*amb A (B*ᵥ(D*ᵥy))*(B*D))*D⁻¹=Bᵀ*amb A (B*ᵥ(D*ᵥy))*B:=by
   calc _=((Dᵀ)⁻¹*Dᵀ)*Bᵀ*amb A (B*ᵥ(D*ᵥy))*B*(D*D⁻¹):=by simp only [Matrix.mul_assoc]
        _=_:=by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mul,mul_one]
 rw [M]
/-- Original physical DT 1-form of BHS C4 angular Hodge,
D T^-1 P y is 2a S n for genuinely noncommuting T,P. -/
lemma actual_RR_covector(D:M6)(hn:D.det≠0)(s n y:Vec){a:ℝ}(z:D*ᵥy=a•n):
 D*ᵥrrVec (Dᵀ*D) (strain D s) y=(2*a)•((diagonal s:M6)*ᵥn):=by
 have ht:(Dᵀ).det≠0:=by rw [Matrix.det_transpose];exact hn
 have F:D*(Dᵀ*D)⁻¹*strain D s=(2:ℝ)•(diagonal s*D):=by
   unfold strain;rw [Matrix.mul_inv_rev,Matrix.mul_smul]
   calc _=(2:ℝ)•((D*D⁻¹)*((Dᵀ)⁻¹*Dᵀ)*diagonal s*D):=by simp only [Matrix.mul_assoc]
        _=_:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),one_mul,one_mul]
 unfold rrVec;rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,F,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,z,Matrix.mulVec_smul,smul_smul]
/-- Actual pure physical logarithmic metric velocity in fixed tangent
frame D^T U. For arbitrary D, its congruence reduces to same prior
5d diagonal-strain velocity; no global coordinate change. -/
def pureV(D:M6)(s:Vec)(q0:ℝ)(U:Frame):M5:=Uᵀ*D*((-q0)•(Dᵀ*D)⁻¹-(Dᵀ*D)⁻¹*strain D s*(Dᵀ*D)⁻¹)*Dᵀ*U
lemma actual_pureV(D:M6)(hn:D.det≠0)(s:Vec)(q0:ℝ)(U:Frame)(ortho:Uᵀ*U=1):pureV D s q0 U=Tvel (diagonal s) q0 U:=by
 have C:D*(Dᵀ*D)⁻¹*Dᵀ=1:=by have H:=actual_metric_congr D (1:M6) hn;simpa using H
 have E:D*((-q0)•(Dᵀ*D)⁻¹-(Dᵀ*D)⁻¹*strain D s*(Dᵀ*D)⁻¹)*Dᵀ=(-q0)•(1:M6)-(2:ℝ)•diagonal s:=by
   unfold strain
   calc _=(-q0)•(D*(Dᵀ*D)⁻¹*Dᵀ)-(2:ℝ)•((D*(Dᵀ*D)⁻¹*Dᵀ)*diagonal s*(D*(Dᵀ*D)⁻¹*Dᵀ)):=by simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
        _=_:=by rw [C,one_mul,mul_one]
 unfold pureV Tvel ChiralNonroundGeneralMetric.tshape
 calc _=Uᵀ*(D*((-q0)•(Dᵀ*D)⁻¹-(Dᵀ*D)⁻¹*strain D s*(Dᵀ*D)⁻¹)*Dᵀ)*U:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [E];simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ortho]
def ones:Vec:=fun _=>1
/-- Actual row diagonal physical profile after **constant coframe**
congruence D. The transformed point Y′=Dy need not unit in ambient
coordinates; n=Y′/a unit, rigorously permitted by GeneralJet. -/
lemma actual_path_read(D:M6)(hn:D.det≠0)(F G:ThreeR)(s y:Vec)(t:ℝ)(hp:Δpath ones s (D*ᵥy) t≠0)(i j:Axis):
 (D*Cform (Dpath D s t) (fun a b c=>F a b c+t*G a b c) y*Dᵀ) i j=cPath F G ones s (D*ᵥy) t i j:=by
 unfold Dpath;rw [actual_Ccongr D (scale s t) hn]
 have S:(scale s t)ᵀ=scale s t:=by unfold scale;rw [Matrix.diagonal_transpose]
 have E:scale s t=diagonal (dPath ones s t):=by ext i j;simp [scale,dPath,ones,Matrix.diagonal]
 unfold Cform;rw [S,E]
 exact (actual_cPath_read F G ones s (D*ᵥy) (fun _=>by simp [ones]) t hp i j).symm
def velocityV(D:M6)(F G:ThreeR)(s y:Vec)(a:ℝ):M6:=Matrix.of (fun i j=>a*deriv (fun t=>(D*Cform (Dpath D s t) (fun i j k=>F i j k+t*G i j k) y*Dᵀ) i j) 0)
lemma actual_velocityV(D:M6)(hn:D.det≠0)(F G:ThreeR)(s y:Vec)(a:ℝ)(regular:∀t,Δpath ones s (D*ᵥy) t≠0):
 velocityV D F G s y a=velocity F G ones s (D*ᵥy) a:=by
 ext i j
 have E:(fun t:ℝ=>(D*Cform (Dpath D s t) (fun i j k=>F i j k+t*G i j k) y*Dᵀ) i j)=(fun t=>cPath F G ones s (D*ᵥy) t i j):=funext fun t=>actual_path_read D hn F G s y t (regular t) i j
 change a*deriv _ 0=a*ones i*ones j*deriv _ 0
 rw [E];simp [ones]
/-- Actual arbitrary noncommuting T,P selected chiral kinetic mixed
Einstein cross. D=R sqrtT and diag s represent arbitrary P by previous
actual_general_representation; trace-free SL6 path and local skew
connection zero checked. Standard SL6-coset covariance and oriented
Hodge frame inputs as earlier, no claim all nonlinear modes. -/
theorem actual_vielbein_cross(A B:AData)(D:M6)(hd:D.det=1)(s y n:Vec)(tr:∑i:Axis,s i=0)(nu:∑i:Axis,n i^2=1)
 {a:ℝ}(ap:0<a)(ha:a^2=Δ0 ones (D*ᵥy))(z:∀i,z0 ones (D*ᵥy) i=a*n i)
 (U:Frame)(ortho:Uᵀ*U=1)(frame:U*Uᵀ=1-vecMulVec n n)(regular:∀t,Δpath ones s (D*ᵥy) t≠0)(f:ℝ):
 ehMix (pureV D s (q ones s (D*ᵥy)) U) (χvel A B n U)+
 (density (proj U (velocityV D (alpha A) (alpha B) s y a)) (proj U (velocityV D (beta A) (beta B) s y a))-
 density (prR B n U) (prB B n U)-density (strainR A s n (q ones s (D*ᵥy)) U) (strainB A s n (q ones s (D*ᵥy)) U))=physRR A B s n U a f:=by
 have hn:D.det≠0:=by rw [hd];norm_num
 rw [actual_pureV D hn s _ U ortho,actual_velocityV D hn _ _ s y a regular,actual_velocityV D hn _ _ s y a regular]
 have C:(diagonal ones:M6)=1:=by unfold ones;exact Matrix.diagonal_one
 have H:((diagonal ones:M6)).det≠0:=by rw [C,Matrix.det_one];norm_num
 rw [←actual_pureRead (diagonal ones) (diagonal s) H _ U ortho]
 change physEH A B ones s (D*ᵥy) n U+physicalG3 A B ones s (D*ᵥy) n a U= _
 exact actual_all_strain_cross A B ones s (D*ᵥy) n (fun _=>by simp [ones]) (by simp [ones]) tr nu ap ha z U ortho frame f
#print axioms actual_delta
#print axioms actual_Q
#print axioms actual_metric_congr
#print axioms actual_Ccongr
#print axioms actual_shape_congr
#print axioms actual_RR_covector
#print axioms actual_pureV
#print axioms actual_path_read
#print axioms actual_velocityV
#print axioms actual_vielbein_cross
end AdS5CFT4.Moduli.ChiralNonroundVielbein
