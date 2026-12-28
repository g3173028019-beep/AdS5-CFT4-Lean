import AdS5CFT4.Protected.GauginoThreeFormClifford
/-! Full real SO(6) scalar action lifted via the already derived SU(4)
congruence of the original chiral Yukawa matrices. The alternating
triple transforms as a symmetric two-fundamental tensor, rather than
matching two abstract dimensions by inspection. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.ThreeForm
open AdS5CFT4.SUSY AdS5CFT4.SUSY.Scalar AdS5CFT4.Protected.KK.InternalTwo
open Matrix
open scoped Matrix
set_option maxHeartbeats 600000
abbrev Mat:=FourByFour
def raw(x y z:Three):Mat:=pack x*(pack y)ᴴ*pack z
lemma raw_covariant(U:RGroup)(x y z:Three):
 raw (rotateSix U x) (rotateSix U y) (rotateSix U z)=transform U (raw x y z):=by
 let A:Mat:=U
 have hu:A∈Matrix.unitaryGroup (Fin 4) ℂ:=(Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
 have hT:A.transpose*A.transposeᴴ=1:=Matrix.mem_unitaryGroup_iff.mp (Matrix.transpose_mem_unitaryGroup_iff.mpr hu)
 have hU:Aᴴ*A=1:=Matrix.mem_unitaryGroup_iff'.mp hu
 unfold raw
 rw [pack_rotate,pack_rotate,pack_rotate]
 change (A*pack x*A.transpose)*(A*pack y*A.transpose)ᴴ*(A*pack z*A.transpose)=A*(pack x*(pack y)ᴴ*pack z)*A.transpose
 simp only [Matrix.conjTranspose_mul]
 calc _=A*pack x*(A.transpose*A.transposeᴴ)*(pack y)ᴴ*(Aᴴ*A)*pack z*A.transpose:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hT,hU];simp [Matrix.mul_assoc]
lemma raw_transpose(x y z:Three):(raw x y z).transpose= -raw z y x:=by
 unfold raw
 have X: (pack x).transpose= -pack x:=(pack_reality x).1
 have Y: ((pack y)ᴴ).transpose= -(pack y)ᴴ:=by
   rw [←Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,(pack_reality y).1,Matrix.conjTranspose_neg]
 have Z: (pack z).transpose= -pack z:=(pack_reality z).1
 simp [Matrix.transpose_mul,X,Y,Z,Matrix.mul_assoc]
def chiral(x y z:Three):Mat:= (1/6:ℂ) •
 (raw x y z-raw y x z+raw y z x-raw z y x+raw z x y-raw x z y)
theorem original_R_covariance(U:RGroup)(x y z:Three):
 chiral (rotateSix U x) (rotateSix U y) (rotateSix U z)=transform U (chiral x y z):=by
 unfold chiral
 simp only [raw_covariant,transform,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
   Matrix.mul_smul,Matrix.smul_mul]
theorem symmetric_chiral(x y z:Three):(chiral x y z).transpose=chiral x y z:=by
 unfold chiral
 simp only [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_sub,raw_transpose]
 ext i j
 simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul]
 ring
theorem antisymmetric_first(x y z:Three):chiral y x z= -chiral x y z:=by
 unfold chiral
 ext i j
 simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul]
 ring
theorem antisymmetric_last(x y z:Three):chiral x z y= -chiral x y z:=by
 unfold chiral
 ext i j
 simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul]
 ring
end AdS5CFT4.Protected.Gaugino.ThreeForm
#print axioms AdS5CFT4.Protected.Gaugino.ThreeForm.original_R_covariance
#print axioms AdS5CFT4.Protected.Gaugino.ThreeForm.symmetric_chiral
