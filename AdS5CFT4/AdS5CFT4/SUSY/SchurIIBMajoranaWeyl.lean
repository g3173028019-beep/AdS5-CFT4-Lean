import AdS5CFT4.SUSY.SchurIIBMajoranaSpinor
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! A genuine real Majorana-Weyl subspace in the given complex
positive-chirality 16-component spinor space. Explicit real and
imaginary parts with respect to the actual antilinear involution
give a real-linear equivalence with two real Majorana-Weyl spinors.
The imaginary RR KSE may couple the two real components; no claim
that either is an independent solution to the complex equation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
lemma majorana16_sub(u v:V16):majorana16 (u-v)=majorana16 u-majorana16 v:=
 MWconj.map_sub u v
lemma majorana16_real_smul(r:ℝ)(v:V16):majorana16 (r • v)=r • majorana16 v:=
 MWconj.map_smul r v

def MWfixed:Submodule ℝ V16 where
 carrier:={v|majorana16 v=v}
 zero_mem':=MWconj.map_zero
 add_mem':=by intro u v hu hv;change majorana16 (u+v)=_;rw [majorana16_add,hu,hv]
 smul_mem':=by intro r v hv;change majorana16 (r • v)=_;rw [majorana16_real_smul,hv]
lemma MWfixed_condition(v:MWfixed):majorana16 v.val=v.val:=v.property

def mwReal(v:V16):MWfixed:=⟨(1/2:ℝ) • (v+majorana16 v),by
 change majorana16 ((1/2:ℝ) • (v+majorana16 v))=_
 rw [majorana16_real_smul,majorana16_add,majorana16_twice,add_comm]⟩
def mwImag(v:V16):MWfixed:=⟨(-Complex.I/2:ℂ) • (v-majorana16 v),by
 change majorana16 ((-Complex.I/2:ℂ) • (v-majorana16 v))=_
 rw [majorana16_smul,majorana16_sub,majorana16_twice]
 have E:star (-Complex.I/2:ℂ)=Complex.I/2:=by simp
 rw [E]
 module⟩
lemma mwReal_add(u v:V16):mwReal (u+v)=mwReal u+mwReal v:=by
 apply Subtype.ext
 change (1/2:ℝ) • ((u+v)+majorana16 (u+v))=
  (1/2:ℝ) • (u+majorana16 u)+(1/2:ℝ) • (v+majorana16 v)
 rw [majorana16_add]
 module
lemma mwImag_add(u v:V16):mwImag (u+v)=mwImag u+mwImag v:=by
 apply Subtype.ext
 change (-Complex.I/2:ℂ) • ((u+v)-majorana16 (u+v))=
  (-Complex.I/2:ℂ) • (u-majorana16 u)+(-Complex.I/2:ℂ) • (v-majorana16 v)
 rw [majorana16_add]
 module
lemma mwReal_smul(r:ℝ)(v:V16):mwReal (r • v)=r • mwReal v:=by
 apply Subtype.ext
 change (1/2:ℝ) • (r • v+majorana16 (r • v))=r • ((1/2:ℝ) • (v+majorana16 v))
 rw [majorana16_real_smul]; module
lemma mwImag_smul(r:ℝ)(v:V16):mwImag (r • v)=r • mwImag v:=by
 apply Subtype.ext
 change (-Complex.I/2:ℂ) • (r • v-majorana16 (r • v))=r • ((-Complex.I/2:ℂ) • (v-majorana16 v))
 rw [majorana16_real_smul,←smul_sub,smul_comm (-Complex.I/2:ℂ) r]
def MWjoin(p:MWfixed×MWfixed):V16:=p.1.val+Complex.I • p.2.val
theorem MW_recombine(v:V16):MWjoin (mwReal v,mwImag v)=v:=by
 unfold MWjoin mwReal mwImag
 change (1/2:ℝ) • (v+majorana16 v)+Complex.I • ((-Complex.I/2:ℂ) • (v-majorana16 v))=v
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
 have H:Complex.I*(-Complex.I/2)=1/2:=by
  ring_nf
  rw [pow_two,Complex.I_mul_I]
  norm_num
 rw [H]
 generalize majorana16 v=w
 change (((1/2:ℝ):ℂ)) • (v+w)+(1/2:ℂ) • (v-w)=v
 have E:((1/2:ℝ):ℂ)=(1/2:ℂ):=by norm_num
 rw [E]
 ext p
 simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
 ring
lemma MWjoin_conj(p:MWfixed×MWfixed):majorana16 (MWjoin p)=p.1.val-Complex.I • p.2.val:=by
 unfold MWjoin
 rw [majorana16_add,majorana16_smul,MWfixed_condition,MWfixed_condition]
 have H:star Complex.I= -Complex.I:=by simp
 rw [H,neg_smul,sub_eq_add_neg]
lemma MWsplit_join(p:MWfixed×MWfixed):(mwReal (MWjoin p),mwImag (MWjoin p))=p:=by
 apply Prod.ext
 · apply Subtype.ext
   change (1/2:ℝ) • (MWjoin p+majorana16 (MWjoin p))=p.1.val
   rw [MWjoin_conj,MWjoin]
   have E:p.1.val+Complex.I • p.2.val+(p.1.val-Complex.I • p.2.val)=p.1.val+p.1.val:=by abel
   rw [E];module
 · apply Subtype.ext
   change (-Complex.I/2:ℂ) • (MWjoin p-majorana16 (MWjoin p))=p.2.val
   rw [MWjoin_conj,MWjoin]
   have E:p.1.val+Complex.I • p.2.val-(p.1.val-Complex.I • p.2.val)=
     Complex.I • p.2.val+Complex.I • p.2.val:=by abel
   rw [E]
   simp only [smul_add,smul_smul]
   have F:(-Complex.I/2)*Complex.I=1/2:=by ring_nf;rw [pow_two,Complex.I_mul_I];norm_num
   rw [F];module
def MajoranaWeylDecomp:V16≃ₗ[ℝ](MWfixed×MWfixed) where
 toFun:=fun v=>(mwReal v,mwImag v)
 invFun:=MWjoin
 left_inv:=MW_recombine
 right_inv:=MWsplit_join
 map_add':=by intro u v;apply Prod.ext;exact mwReal_add u v;exact mwImag_add u v
 map_smul':=by intro r v;apply Prod.ext;exact mwReal_smul r v;exact mwImag_smul r v
theorem MWfixed_real_dim:Module.finrank ℝ MWfixed=16:=by
 have H:=LinearEquiv.finrank_eq MajoranaWeylDecomp
 rw [real_initial_dim,Module.finrank_prod] at H
 omega
#print axioms MW_recombine
#print axioms MWsplit_join
#print axioms MWfixed_real_dim
end AdS5CFT4.SUSY.IIBSpin
