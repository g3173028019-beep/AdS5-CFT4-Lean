import AdS5CFT4.SUSY.DoubleQTensor
import AdS5CFT4.SUSY.DoubletonGram
/-! Actual highest half-BPS scalar bilinear in the free physical
double singleton. We do not assign a supermultiplet character:
Poincare Q and conformal S act by the literal one-site oscillator
operators with the measured graded tensor coproduct. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
open IndexDifferential (parityOp parity_read cLeft cRight cLeft_read cRight_read)
def oddTwo(A:Op):Module.End ℂ DoubleFock:=
 TensorProduct.map A LinearMap.id+TensorProduct.map parityOp A
theorem oddTwo_read(A:Op)(u v:Fock):
 oddTwo A (u ⊗ₜ[ℂ] v)=A u ⊗ₜ[ℂ] v+parityOp u ⊗ₜ[ℂ] A v:=by simp [oddTwo]
theorem evenTwo_read(A:Op)(u v:Fock):
 doubleOp A (u ⊗ₜ[ℂ] v)=A u ⊗ₜ[ℂ] v+u ⊗ₜ[ℂ] A v:=by simp [doubleOp]
def labels:Finset (Fin 4):={0,1}
def Z:Fock:=basis (0,labels)
def primary:DoubleFock:=Z ⊗ₜ[ℂ] Z
lemma labels_card:labels.card=2:=by decide
lemma Z_nonzero:Z≠0:=basis.ne_zero _
lemma Z_even:parityOp Z=Z:=by
 unfold Z;rw [parity_read,labels_card];norm_num
lemma Z_physical:central Z=0:=by
 unfold Z;rw [central_read,(charge_zero_iff _ _).2 (by simp [legal,na,nb,labels_card]),zero_smul]
lemma Z_energy:energy Z=Z:=by
 unfold Z;rw [energy_read,dim_zero,one_smul]
lemma Z_K(i j:Fin 2):K i j Z=0:=by
 simp [Z,K,Module.End.mul_apply,annih_basis]
lemma Z_S(i:Fin 2)(a:Fin 4):S i a Z=0:=by
 simp [Z,S,Module.End.mul_apply,annih_basis]
lemma Z_Sbar(i:Fin 2)(a:Fin 4):Sbar i a Z=0:=by
 simp [Z,Sbar,Module.End.mul_apply,annih_basis]
lemma Z_Rraise(a b:Fin 4)(h:a<b):R a b Z=0:=by
 unfold R
 rw [if_neg h.ne,LinearMap.sub_apply,LinearMap.zero_apply,sub_zero]
 change fCreate a (fAnnih b Z)=0
 by_cases H:b∈labels
 · have A:a∈labels:=by
    fin_cases a <;> fin_cases b <;> simp [labels] at h H ⊢
   have H':a∈labels.erase b:=Finset.mem_erase.mpr ⟨h.ne,A⟩
   rw [Z,fAnnih_basis_present b _ _ H,map_smul,fCreate_basis,fermSign_present a _ H',zero_smul,smul_zero]
 · rw [Z,fAnnih_basis_absent b _ _ H,map_zero]
lemma Z_weights(a:Fin 4):
 R a a Z=(if a∈labels then (1/2:ℂ) else -1/2) • Z:=by
 unfold Z
 rw [Rdiag_read]
 by_cases ha:a∈labels <;>simp [rEig,labels_card,ha] <;>ring_nf
lemma primary_nonzero:primary≠0:=by
 unfold primary Z
 rw [←show doubleBasis ((0,labels),(0,labels))=basis (0,labels) ⊗ₜ[ℂ] basis (0,labels) from by simp [doubleBasis]]
 exact doubleBasis.ne_zero _
theorem true_highest_primary:
 primary≠0∧cLeft primary=0∧cRight primary=0∧doubleOp energy primary=2 • primary∧
 (∀i j:Fin 2,doubleOp (K i j) primary=0)∧
 (∀i:Fin 2,∀a:Fin 4,oddTwo (S i a) primary=0∧oddTwo (Sbar i a) primary=0)∧
 (∀a b:Fin 4,a<b→doubleOp (R a b) primary=0):=by
 refine ⟨primary_nonzero,?_,?_,?_,?_,?_,?_⟩
 · simp [primary,cLeft_read,Z_physical]
 · simp [primary,cRight_read,Z_physical]
 · rw [primary,evenTwo_read,Z_energy,two_smul]
 · intro i j;simp [primary,evenTwo_read,Z_K]
 · intro i a;simp [primary,oddTwo_read,Z_S,Z_Sbar]
 · intro a b h;simp [primary,evenTwo_read,Z_Rraise a b h]
theorem primary_Rweights(a:Fin 4):
 doubleOp (R a a) primary=(if a∈labels then (1:ℂ) else -1) • primary:=by
 rw [primary,evenTwo_read,Z_weights,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,←add_smul]
 by_cases h:a∈labels <;>simp [h] <;>ring_nf <;>simp
lemma Q_inactive(i:Fin 2)(a:Fin 4)(h:a∉labels):Q i a Z=0:=by
 unfold Q Z
 rw [Module.End.mul_apply,fAnnih_basis_absent a _ _ h,map_zero]
lemma Qbar_inactive(i:Fin 2)(a:Fin 4)(h:a∈labels):Qbar i a Z=0:=by
 unfold Qbar Z
 simp [Module.End.mul_apply,fCreate_basis,fermSign_present a _ h]
theorem actual_half_null(i:Fin 2)(a:Fin 4):
 (a∉labels → oddTwo (Q i a) primary=0)∧(a∈labels → oddTwo (Qbar i a) primary=0):=by
 constructor
 · intro h;simp [primary,oddTwo_read,Q_inactive i a h]
 · intro h;simp [primary,oddTwo_read,Qbar_inactive i a h]
#print axioms true_highest_primary
#print axioms primary_Rweights
#print axioms actual_half_null
end AdS5CFT4.SUSY.Singleton.Stress
