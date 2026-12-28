import AdS5CFT4.SUSY.PWMMVectorAlgebra
import AdS5CFT4.SUSY.PWMMFermion
import AdS5CFT4.SUSY.CylinderQuaternionSpin
/-! Actual Pauli action carried by the original 10d MW Clifford
module on the right-invariant sphere. The fermion orbital operator
acts on the actual finite colour matrices, not on an independent
postulated spin-doublet label. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.PWMM
open AdS5CFT4.SUSY.PWMM (L CMat orbitalC)
open AdS5CFT4.SUSY.IIBSpin.Cylinder (J)
abbrev Ψ(k:ℕ):=S32→CMat k
abbrev Op(k:ℕ):=Ψ k→ₗ[ℂ]Ψ k
def σ(i:Fin 3):M32:=Complex.I • J i
lemma σsq(i:Fin 3):σ i*σ i=1:=by
 rw [σ,smul_mul_smul,Complex.I_mul_I,Cylinder.Jsq,neg_one_smul,neg_neg]
lemma σ01:σ 0*σ 1=Complex.I • σ 2:=by
 simp [σ,smul_mul_smul,Cylinder.J01,smul_smul]
lemma σ12:σ 1*σ 2=Complex.I • σ 0:=by
 simp [σ,smul_mul_smul,Cylinder.J12,smul_smul]
lemma σ20:σ 2*σ 0=Complex.I • σ 1:=by
 simp [σ,smul_mul_smul,Cylinder.J20,smul_smul]
lemma σ10:σ 1*σ 0= -Complex.I • σ 2:=by
 simp [σ,smul_mul_smul,Cylinder.J10,smul_smul]
lemma σ21:σ 2*σ 1= -Complex.I • σ 0:=by
 simp [σ,smul_mul_smul,Cylinder.J21,smul_smul]
lemma σ02:σ 0*σ 2= -Complex.I • σ 1:=by
 simp [σ,smul_mul_smul,Cylinder.J02,smul_smul]
def spinOp(k:ℕ)(A:M32):Op k where
 toFun P s:=∑t:S32,A s t • P t
 map_add' P Q:=by funext s;simp [smul_add,Finset.sum_add_distrib]
 map_smul' c P:=by funext s;simp [Finset.smul_sum,smul_smul,mul_comm]
lemma spinOp_one(k:ℕ):spinOp k 1=1:=by
 apply LinearMap.ext;intro P;funext s
 change (∑t:S32,(1:M32) s t • P t)=P s
 rw [Finset.sum_eq_single s]
 · simp
 · intro i _ h;simp [Matrix.one_apply,Ne.symm h]
 · simp
lemma spinOp_smul(k:ℕ)(c:ℂ)(A:M32):spinOp k (c • A)=c • spinOp k A:=by
 apply LinearMap.ext;intro P;funext s
 change (∑t:S32,(c • A) s t • P t)=c • ∑t:S32,A s t • P t
 simp [Finset.smul_sum,smul_smul]
lemma spinOp_mul(k:ℕ)(A B:M32):spinOp k (A*B)=spinOp k A*spinOp k B:=by
 apply LinearMap.ext;intro P;funext s
 change (∑t:S32,(A*B) s t • P t)=∑u:S32,A s u • ∑t:S32,B u t • P t
 simp only [Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
 exact Finset.sum_comm
def O(k:ℕ)(i:Fin 3):Op k where
 toFun P s:=L k i (P s)
 map_add' P Q:=by funext s;exact map_add _ _ _
 map_smul' c P:=by funext s;exact map_smul (L k i) c (P s)
def S(k:ℕ)(i:Fin 3):Op k:=spinOp k (σ i)
lemma spin_orb_comm(k:ℕ)(i j:Fin 3):O k j*S k i=S k i*O k j:=by
 apply LinearMap.ext;intro P;funext s
 change L k j (∑t:S32,σ i s t • P t)=∑t:S32,σ i s t • L k j (P t)
 simp [map_sum,map_smul]
lemma Sprod(k:ℕ)(i j:Fin 3):S k i*S k j=spinOp k (σ i*σ j):=(spinOp_mul k _ _).symm
lemma Ssq(k:ℕ)(i:Fin 3):S k i*S k i=1:=by rw [Sprod,σsq,spinOp_one]
lemma S01(k:ℕ):S k 0*S k 1=Complex.I • S k 2:=by rw [Sprod,σ01,spinOp_smul];rfl
lemma S12(k:ℕ):S k 1*S k 2=Complex.I • S k 0:=by rw [Sprod,σ12,spinOp_smul];rfl
lemma S20(k:ℕ):S k 2*S k 0=Complex.I • S k 1:=by rw [Sprod,σ20,spinOp_smul];rfl
lemma S10(k:ℕ):S k 1*S k 0= -Complex.I • S k 2:=by rw [Sprod,σ10,spinOp_smul];rfl
lemma S21(k:ℕ):S k 2*S k 1= -Complex.I • S k 0:=by rw [Sprod,σ21,spinOp_smul];rfl
lemma S02(k:ℕ):S k 0*S k 2= -Complex.I • S k 1:=by rw [Sprod,σ02,spinOp_smul];rfl
lemma O01(k:ℕ):O k 0*O k 1-O k 1*O k 0=Complex.I • O k 2:=by
 apply LinearMap.ext;intro P;funext s
 exact AdS5CFT4.SUSY.PWMM.L01 k (P s)
lemma O12(k:ℕ):O k 1*O k 2-O k 2*O k 1=Complex.I • O k 0:=by
 apply LinearMap.ext;intro P;funext s
 exact AdS5CFT4.SUSY.PWMM.L12 k (P s)
lemma O20(k:ℕ):O k 2*O k 0-O k 0*O k 2=Complex.I • O k 1:=by
 apply LinearMap.ext;intro P;funext s
 exact AdS5CFT4.SUSY.PWMM.L20 k (P s)
def Tspin(k:ℕ):Op k:=S k 0*O k 0+S k 1*O k 1+S k 2*O k 2
def Cspin(k:ℕ):Op k:=O k 0*O k 0+O k 1*O k 1+O k 2*O k 2
lemma actual_Cspin(k:ℕ)(P:Ψ k)(s:S32):Cspin k P s=orbitalC k (P s):=rfl
lemma mixed_pair(k:ℕ)(i j:Fin 3):
 (S k i*O k i)*(S k j*O k j)=(S k i*S k j)*(O k i*O k j):=by
 calc _=S k i*(O k i*S k j)*O k j:=by noncomm_ring
      _=_:=by rw [spin_orb_comm];noncomm_ring
theorem actual_spin_orbital(k:ℕ):Tspin k*Tspin k+Tspin k=Cspin k:=by
 unfold Tspin Cspin
 simp only [add_mul,mul_add,mixed_pair,Ssq,one_mul,S01,S02,S10,S12,S20,S21]
 calc
  _=O k 0*O k 0+O k 1*O k 1+O k 2*O k 2+
    (Complex.I • S k 2)*(O k 0*O k 1-O k 1*O k 0)+
    (Complex.I • S k 0)*(O k 1*O k 2-O k 2*O k 1)+
    (Complex.I • S k 1)*(O k 2*O k 0-O k 0*O k 2)+
    (S k 0*O k 0+S k 1*O k 1+S k 2*O k 2):=by
       simp only [mul_sub,smul_mul_assoc,neg_smul,neg_mul];module
  _=_:=by rw [O01,O12,O20,smul_mul_smul,smul_mul_smul,smul_mul_smul,Complex.I_mul_I];module
#print axioms actual_Cspin
#print axioms actual_spin_orbital
end AdS5CFT4.SUSY.IIBSpin.PWMM
