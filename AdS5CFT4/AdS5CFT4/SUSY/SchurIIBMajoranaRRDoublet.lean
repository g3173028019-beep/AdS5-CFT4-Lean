import AdS5CFT4.SUSY.SchurIIBMajoranaWeyl
import AdS5CFT4.SUSY.SchurD3MajoranaDoublet
/-! The actual imaginary IIB gravitino five-form coefficient is
a real Majorana-compatible operator multiplied by i. Reproduce
its real two-MW coupling in the actual Clifford representation,
rather than claiming its two real components separately solve
the complex flux equation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
def realOperator(A:M32):Prop:=∀v:V32,majoranaC (A *ᵥ v)=A *ᵥ majoranaC v
lemma realOp_mul{A B:M32}(hA:realOperator A)(hB:realOperator B):realOperator (A*B):=by
 intro v
 rw [←Matrix.mulVec_mulVec,hA,hB,Matrix.mulVec_mulVec]
lemma realOp_add{A B:M32}(hA:realOperator A)(hB:realOperator B):realOperator (A+B):=by
 intro v
 rw [Matrix.add_mulVec,majoranaC_add,hA,hB,Matrix.add_mulVec]
lemma realOp_real_smul(r:ℝ)(A:M32)(hA:realOperator A):realOperator ((r:ℂ) • A):=by
 intro v
 rw [Matrix.smul_mulVec,majoranaC_smul,hA,Matrix.smul_mulVec]
 have E:star (r:ℂ)=(r:ℂ):=by simp
 rw [E]
lemma realOp_GA(i:Fin 5):realOperator (GA i):=Majorana_Clifford (Sum.inl i)
lemma realOp_GS(i:Fin 5):realOperator (GS i):=Majorana_Clifford (Sum.inr i)
lemma realOp_va:realOperator va:=by
 exact realOp_mul (realOp_mul (realOp_mul (realOp_mul (realOp_GA 0) (realOp_GA 1)) (realOp_GA 2)) (realOp_GA 3)) (realOp_GA 4)
lemma realOp_vs:realOperator vs:=by
 exact realOp_mul (realOp_mul (realOp_mul (realOp_mul (realOp_GS 0) (realOp_GS 1)) (realOp_GS 2)) (realOp_GS 3)) (realOp_GS 4)
lemma realOp_zero:realOperator (0:M32):=by
 intro v
 unfold majoranaC
 rw [Matrix.zero_mulVec,Matrix.zero_mulVec]
 have E:conjV (0:V32)=0:=by ext p;change star (0:ℂ)=0;simp
 rw [E,Matrix.mulVec_zero]
lemma realOp_sum{I:Type*}(s:Finset I)(A:I→M32)(h:∀i∈s,realOperator (A i)):
 realOperator (∑i∈s,A i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using realOp_zero
 | insert i s hi ih=>
    rw [Finset.sum_insert hi]
    exact realOp_add (h i (Finset.mem_insert_self _ _)) (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
/-- General actual real Levi-Civita spin bivector connection is
Majorana compatible, independently of a particular coframe. -/
theorem real_spin_connection(W:I10→I10→ℝ):
 realOperator (∑i:I10,∑j:I10,(W i j:ℂ) • (g10 i*g10 j)):=by
 apply realOp_sum;intro i hi
 apply realOp_sum;intro j hj
 exact realOp_real_smul _ _ (realOp_mul (Majorana_Clifford i) (Majorana_Clifford j))
def realRR(f:ℝ)(i:I10):M32:=((f/16:ℝ):ℂ) • ((va+vs)*g10 i)
def physicalRR(f:ℝ)(i:I10):M32:=(1/2:ℂ) • (rrPhysical f*g10 i)
theorem RR_imaginary_coefficient(f:ℝ)(i:I10):physicalRR f i=Complex.I • realRR f i:=by
 unfold physicalRR rrPhysical rrUnit realRR
 simp only [smul_mul_assoc,smul_smul]
 congr 1
 push_cast;ring
lemma realRR_real(f:ℝ)(i:I10):realOperator (realRR f i):=
 realOp_real_smul _ _ (realOp_mul (realOp_add realOp_va realOp_vs) (Majorana_Clifford i))
lemma chirality_va:chirality*va= -(va*chirality):=by
 rw [aVolume]
 simp [chirality,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg,smul_neg,neg_smul]
lemma chirality_vs:chirality*vs= -(vs*chirality):=by
 rw [sVolume]
 simp [chirality,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg,smul_neg,neg_smul]
lemma realRR_even(f:ℝ)(i:I10):chirality*realRR f i=realRR f i*chirality:=by
 unfold realRR
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun X:M32=>((f/16:ℝ):ℂ) • X)
 have H:chirality*(va+vs)= -((va+vs)*chirality):=by
  rw [mul_add,chirality_va,chirality_vs,add_mul,neg_add]
 calc
  _=(chirality*(va+vs))*g10 i:=by noncomm_ring
  _= -((va+vs)*(chirality*g10 i)):=by rw [H,neg_mul,mul_assoc]
  _=_:=by rw [chirality_anti10,mul_neg,neg_neg,mul_assoc]
def realRR16(f:ℝ)(i:I10):M16:=(realRR f i).submatrix Sum.inl Sum.inl
lemma realRR_left(f:ℝ)(i:I10)(v:V16):
 realRR f i *ᵥ left v=left (realRR16 f i *ᵥ v):=by
 have E:chirality *ᵥ (left v)=left v:=by
  ext p;rcases p with p|p<;>simp [left,chirality,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
 have H:chirality *ᵥ (realRR f i *ᵥ left v)=realRR f i *ᵥ left v:=by
  rw [Matrix.mulVec_mulVec,realRR_even,←Matrix.mulVec_mulVec,E]
 rw [positive_chiral_left _ H]
 apply congrArg left
 ext p
 simp [realRR16,Matrix.mulVec,dotProduct,left,Fintype.sum_sum_type,Matrix.submatrix_apply]
theorem realRR16_real(f:ℝ)(i:I10)(v:V16):
 majorana16 (realRR16 f i *ᵥ v)=realRR16 f i *ᵥ majorana16 v:=by
 apply left_inj_real
 rw [←majorana_left,←realRR_left,realRR_real f i,majorana_left,realRR_left]
def realRR_MW(f:ℝ)(i:I10)(v:MWfixed):MWfixed:=⟨realRR16 f i *ᵥ v.val,by
 change majorana16 (realRR16 f i *ᵥ v.val)=_
 rw [realRR16_real,MWfixed_condition]⟩
/-- Actual RR term in the complex chiral gravitino equation. -/
theorem complex_gravitino_to_real(f:ℝ)(i:I10)(u v du dv:MWfixed):
 MWjoin (du,dv)+((physicalRR f i).submatrix Sum.inl Sum.inl) *ᵥ MWjoin (u,v)=0↔
 du-realRR_MW f i v=0 ∧ dv+realRR_MW f i u=0:=by
 have E:MWjoin (du,dv)+((physicalRR f i).submatrix Sum.inl Sum.inl) *ᵥ MWjoin (u,v)=
   MWjoin (du-realRR_MW f i v,dv+realRR_MW f i u):=by
  rw [RR_imaginary_coefficient]
  change MWjoin (du,dv)+(Complex.I • realRR16 f i) *ᵥ MWjoin (u,v)=_
  unfold MWjoin
  simp only [Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
  change du.val+Complex.I • dv.val+(Complex.I • (realRR16 f i *ᵥ u.val)-
      realRR16 f i *ᵥ v.val)=
    du.val-realRR16 f i *ᵥ v.val+
      Complex.I • (dv.val+realRR16 f i *ᵥ u.val)
  module
 rw [E]
 constructor
 · intro H
   have J:MWjoin (du-realRR_MW f i v,dv+realRR_MW f i u)=MWjoin (0,0):=by
    simpa [MWjoin] using H
   have K:=MajoranaWeylDecomp.symm.injective J
   exact ⟨congrArg Prod.fst K,congrArg Prod.snd K⟩
 · rintro ⟨A,B⟩
   rw [A,B];simp [MWjoin]
#print axioms real_spin_connection
#print axioms RR_imaginary_coefficient
#print axioms realRR16_real
#print axioms complex_gravitino_to_real
end AdS5CFT4.SUSY.IIBSpin
