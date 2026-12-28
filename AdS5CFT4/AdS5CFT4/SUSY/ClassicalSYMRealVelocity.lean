import AdS5CFT4.SUSY.ClassicalSYMVariation

/-! Real on actual Majorana-Weyl parameters: the matrix C=B^T H
used in δA is the true Majorana rewriting of the Hermitian
Dirac adjoint, and its vector bilinear is real on the Majorana
fixed subspace. Generic finite matrix identities isolate the
proof from large concrete 32x32 definitional reductions. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin

section Generic
variable {I:Type*}[Fintype I][DecidableEq I]

lemma conj_fixed_read(B:Matrix I I ℂ)(u:I→ℂ)(sq:B*B=1)
 (h:B *ᵥ conjV u=u):conjV u=B *ᵥ u:=by
 have E:=congrArg (fun x=>B *ᵥ x) h
 rwa [Matrix.mulVec_mulVec,sq,Matrix.one_mulVec] at E

lemma majorana_adjoint_read(B H A:Matrix I I ℂ)(u v:I→ℂ)
 (sq:B*B=1)(sym:Bᵀ=B)(hu:B *ᵥ conjV u=u):
 u ⬝ᵥ ((B*H*A) *ᵥ v)=conjV u ⬝ᵥ ((H*A) *ᵥ v):=by
 rw [conj_fixed_read B u sq hu,mul_assoc]
 calc
  _=u ⬝ᵥ (Bᵀ *ᵥ ((H*A) *ᵥ v)):=by rw [sym,Matrix.mulVec_mulVec]
  _=((H*A) *ᵥ v) ⬝ᵥ (B *ᵥ u):=Matrix.dotProduct_transpose_mulVec B u _
  _=_:=dotProduct_comm _ _

lemma bilinear_real_of_fixed(B A:Matrix I I ℂ)(u v:I→ℂ)
 (sq:B*B=1)(hu:B *ᵥ conjV u=u)(hv:B *ᵥ conjV v=v)(real:Bᵀ*mbar A*B=A):
 star (u ⬝ᵥ (A *ᵥ v))=u ⬝ᵥ (A *ᵥ v):=by
 calc
  _=conjV u ⬝ᵥ (mbar A *ᵥ conjV v):=by
   rw [←conjV_mulVec]
   simp [dotProduct,conjV,star_sum,star_mul,mul_comm]
  _=(B *ᵥ u) ⬝ᵥ (mbar A *ᵥ (B *ᵥ v)):=by
   rw [conj_fixed_read B u sq hu,conj_fixed_read B v sq hv]
  _=(mbar A *ᵥ (B *ᵥ v)) ⬝ᵥ (B *ᵥ u):=dotProduct_comm _ _
  _=u ⬝ᵥ (Bᵀ *ᵥ (mbar A *ᵥ (B *ᵥ v))):=(Matrix.dotProduct_transpose_mulVec B u _).symm
  _=_:=by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,real]
lemma conjugated_product (B H G:Matrix I I ℂ)(c:ℂ):
 B*(B*(-H)*(c • G))*B= -(c • ((B*B)*(H*(G*B)))):=by
 simp only [neg_mul,mul_neg,mul_smul_comm,smul_mul_assoc]
 noncomm_ring
 simp [smul_neg]
end Generic

lemma physical_pair(u v:V32)(A:M32)(h:majoranaC u=u):
 bil u v (chargeC*A)=conjV u ⬝ᵥ ((realH*A) *ᵥ v):=
 majorana_adjoint_read majoranaB realH A u v majoranaB_square majoranaT h

lemma realH_bar:mbar realH= -realH:=by
 rw [realH,mbar_neg,g10_bar]
 norm_num [timeIdx,im10,signA]

lemma realH_B:realH*majoranaB= -(majoranaB*realH):=by
 rw [realH,neg_mul,gammaB,show im10 timeIdx=(-1:ℂ) by norm_num [timeIdx,im10,signA],
   neg_one_smul,neg_neg,mul_neg,neg_neg]

lemma vector_matrix_real(i:I10):majoranaBᵀ*mbar (chargeC*g10 i)*majoranaB=chargeC*g10 i:=by
 rw [majoranaT,mbar_mul,chargeC,mbar_mul,majoranaB_bar,realH_bar,g10_bar]
 -- normalize as a product of the real Majorana matrix and its charge matrix
 calc
  _= -(im10 i • ((majoranaB*majoranaB)*(realH*(g10 i*majoranaB)))):=by
    exact conjugated_product majoranaB realH (g10 i) (im10 i)
  _= -(im10 i • (realH*(im10 i • (majoranaB*g10 i)))):=by rw [majoranaB_square,one_mul,gammaB]
  _= -( (im10 i*im10 i) • ((realH*majoranaB)*g10 i)):=by rw [mul_smul_comm,smul_smul,←mul_assoc]
  _=majoranaB*realH*g10 i:=by rw [im_sq,one_smul,realH_B,neg_mul,neg_neg]

theorem velocity_real(u v:V32)(hu:isMW u)(hv:isMW v)(i:I10):
 star (velocity u v i)=velocity u v i:=by
 have E:star (vectorBil u v i)=vectorBil u v i:=
  bilinear_real_of_fixed majoranaB (chargeC*g10 i) u v majoranaB_square hu.1 hv.1 (vector_matrix_real i)
 rw [velocity,star_mul,E]
 norm_num [mul_comm]
#print axioms physical_pair
#print axioms velocity_real
end AdS5CFT4.SUSY.ClassicalSYM
