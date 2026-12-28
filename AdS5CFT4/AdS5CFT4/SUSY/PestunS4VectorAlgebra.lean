import AdS5CFT4.SUSY.PestunS4Initial
import AdS5CFT4.SUSY.ClassicalSYMBilinear

/-! The actual complexified CKS vector in stereographic coordinate
components, using the previously checked concrete CΓ bilinear.
Its expansion is not assumed from conformal symmetry: translation,
rotation/dilation and special conformal coefficients follow by
actual Clifford transpose and product identities. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunS4
open IIBSpin ClassicalSYM EuInstanton

lemma gam_charge(i:Fin 4):(gam i)ᵀ*chargeC= -(chargeC*gam i):=by
 unfold gam EΓ
 rw [Matrix.transpose_smul,smul_mul_assoc,charge_intertwine,mul_smul_comm,smul_neg]
lemma gam_symm(i:Fin 4):(chargeC*gam i)ᵀ=chargeC*gam i:=by
 rw [Matrix.transpose_mul,charge_skew,mul_neg,gam_charge,neg_neg]
lemma slash_charge(x:X4):(xslash x)ᵀ*chargeC= -(chargeC*xslash x):=by
 unfold xslash
 rw [Matrix.transpose_sum]
 simp only [Matrix.transpose_smul,Finset.sum_mul,smul_mul_assoc,gam_charge,smul_neg,Finset.sum_neg_distrib,Finset.mul_sum,mul_smul_comm]
lemma slash_sandwich(i:Fin 4)(x:X4):
 xslash x*gam i*xslash x=(2*(x i:ℂ)) • xslash x-(sqNorm x:ℂ) • gam i:=by
 have H:=gam_xslash_anti i x
 have E:xslash x*gam i=(2*(x i:ℂ)) • (1:M32)-gam i*xslash x:=
  eq_sub_of_add_eq ((add_comm _ _).trans H)
 rw [E,sub_mul,smul_mul_assoc,one_mul,mul_assoc,xslash_sq,mul_smul_comm,mul_one]

section Generic
variable {I:Type*}[Fintype I][DecidableEq I]
def bform(u v:I→ℂ)(A:Matrix I I ℂ):ℂ:=u ⬝ᵥ (A *ᵥ v)
lemma b_left_mul(u v:I→ℂ)(Q A:Matrix I I ℂ):bform (Q *ᵥ u) v A=bform u v (Qᵀ*A):=by
 unfold bform
 rw [dotProduct_comm,←Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec]
lemma b_right_mul(u v:I→ℂ)(Q A:Matrix I I ℂ):bform u (Q *ᵥ v) A=bform u v (A*Q):=by
 simp [bform,Matrix.mulVec_mulVec]
lemma b_expand(u v:I→ℂ)(A:Matrix I I ℂ)(sym:Aᵀ=A):
 bform (u+v) (u+v) A=bform u u A+2*bform u v A+bform v v A:=by
 unfold bform
 simp [Matrix.mulVec_add,add_dotProduct,dotProduct_add]
 have E:=Matrix.dotProduct_transpose_mulVec A u v
 rw [sym] at E
 rw [←E]
 ring
lemma b_scale(u v:I→ℂ)(A:Matrix I I ℂ)(z:ℂ):
 bform (z • u) (z • v) A=z^2*bform u v A:=by
 simp [bform,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,pow_two,mul_assoc]
end Generic

def northP(s:V32)(i:Fin 4):ℂ:=bil s s (chargeC*gam i)
def southK(c:V32)(i:Fin 4):ℂ:=bil c c (chargeC*gam i)
def mixedM(s c:V32)(i j:Fin 4):ℂ:=2*bil s c (chargeC*gam i*gam j)
def dilScale(s c:V32):ℂ:=2*bil s c chargeC
def coordVector(r:ℝ)(x:X4)(s c:V32)(i:Fin 4):ℂ:=
 (omega r x:ℂ)⁻¹*bil (wave r x s c) (wave r x s c) (chargeC*gam i)

lemma vector_unscale(r:ℝ)(x:X4)(s c:V32)(i:Fin 4):
 coordVector r x s c i=bil (rawWave x s c) (rawWave x s c) (chargeC*gam i):=by
 unfold coordVector wave
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 change (omega r x:ℂ)⁻¹*bform ((rootOmega r x:ℂ) • rawWave x s c) ((rootOmega r x:ℂ) • rawWave x s c) (chargeC*gam i)=_
 rw [b_scale]
 have H:((rootOmega r x:ℝ):ℂ)^2=(omega r x:ℂ):=by exact_mod_cast Real.sq_sqrt (omega_pos r x).le
 rw [H,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (omega_pos r x).ne'),one_mul]
 rfl

lemma cross_read(s c:V32)(x:X4)(i:Fin 4):
 2*bil s (xslash x *ᵥ c) (chargeC*gam i)=∑j:Fin 4,(x j:ℂ)*mixedM s c i j:=by
 change 2*bform s (xslash x *ᵥ c) (chargeC*gam i)=_
 rw [b_right_mul]
 unfold xslash mixedM
 simp only [Finset.mul_sum,mul_smul_comm]
 change 2*bil s c (∑j:Fin 4,(x j:ℂ) • (chargeC*gam i*gam j))=_
 have H(A:Fin 4→M32):bil s c (∑j:Fin 4,A j)=∑j:Fin 4,bil s c (A j):=by
  unfold bil
  simp [Matrix.sum_mulVec,dotProduct_sum]
 rw [H,Finset.mul_sum]
 simp_rw [bil_smul]
 apply Finset.sum_congr rfl
 intro j hj;ring

lemma special_read(c:V32)(x:X4)(i:Fin 4):
 bil (xslash x *ᵥ c) (xslash x *ᵥ c) (chargeC*gam i)=
 (sqNorm x:ℂ)*southK c i-2*(x i:ℂ)*(∑j:Fin 4,(x j:ℂ)*southK c j):=by
 change bform (xslash x *ᵥ c) (xslash x *ᵥ c) (chargeC*gam i)=_
 rw [b_left_mul,b_right_mul,←mul_assoc (xslash x)ᵀ chargeC,slash_charge,
    show -(chargeC*xslash x)*gam i*xslash x= -(chargeC*(xslash x*gam i*xslash x)) by
     simp only [neg_mul,mul_assoc],slash_sandwich]
 rw [show -(chargeC*((2*(x i:ℂ)) • xslash x-(sqNorm x:ℂ) • gam i))=
   (sqNorm x:ℂ) • (chargeC*gam i)-(2*(x i:ℂ)) • (chargeC*xslash x) by
    simp only [mul_sub,mul_smul_comm,neg_sub]]
 change bil c c ((sqNorm x:ℂ) • (chargeC*gam i)-(2*(x i:ℂ)) • (chargeC*xslash x))=_
 rw [bil_sub,bil_smul,bil_smul]
 unfold southK
 have H:bil c c (chargeC*xslash x)=∑j:Fin 4,(x j:ℂ)*bil c c (chargeC*gam j):=by
  unfold xslash bil
  simp [Finset.mul_sum,mul_smul_comm,Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
 rw [H]

theorem actual_vector_polynomial(r:ℝ)(x:X4)(s c:V32)(i:Fin 4):
 coordVector r x s c i=
 northP s i+(∑j:Fin 4,(x j:ℂ)*mixedM s c i j)+
  (sqNorm x:ℂ)*southK c i-2*(x i:ℂ)*(∑j:Fin 4,(x j:ℂ)*southK c j):=by
 rw [vector_unscale,rawWave]
 change bform (s+xslash x *ᵥ c) (s+xslash x *ᵥ c) (chargeC*gam i)=_
 rw [b_expand _ _ _ (gam_symm i)]
 change northP s i+2*bil s (xslash x *ᵥ c) (chargeC*gam i)+bil (xslash x *ᵥ c) (xslash x *ᵥ c) (chargeC*gam i)=_
 rw [cross_read,special_read]
 ring

theorem mixed_symmetric(s c:V32)(i j:Fin 4):
 mixedM s c i j+mixedM s c j i=if i=j then 2*dilScale s c else 0:=by
 unfold mixedM dilScale
 rw [←mul_add,←bil_add,show chargeC*gam i*gam j+chargeC*gam j*gam i=
   chargeC*(gam i*gam j+gam j*gam i) by simp only [mul_add,mul_assoc],gam_cliff]
 split_ifs
 · simp [mul_smul_comm,bil_smul]
 · simp [bil]

#print axioms actual_vector_polynomial
#print axioms mixed_symmetric
end AdS5CFT4.SUSY.PestunS4
