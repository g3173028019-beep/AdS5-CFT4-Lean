import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.PenroseCharge
open MvPolynomial Finset
open scoped Classical
abbrev A:=Fin 6
abbrev P:=MvPolynomial A ℂ
def coord(i:A):P:=if i=0 then X 0+C Complex.I*X 1 else if i=1 then X 0-C Complex.I*X 1 else X i
def invCoord(i:A):P:=if i=0 then C ((2:ℂ)⁻¹)*(X 0+X 1) else if i=1 then C ((2*Complex.I)⁻¹)*(X 0-X 1) else X i
def pull:P→ₐ[ℂ] P:=aeval coord
def push:P→ₐ[ℂ] P:=aeval invCoord
lemma pull_X(i:A):pull (X i)=coord i:=by simp [pull]
lemma push_X(i:A):push (X i)=invCoord i:=by simp [push]
lemma pull_C(c:ℂ):pull (C c)=C c:=by simp [pull]
lemma push_C(c:ℂ):push (C c)=C c:=by simp [push]
lemma half2:(2:P)*C ((2:ℂ)⁻¹)=1:=by rw [←map_ofNat C 2,←map_mul];norm_num
lemma ih2:(2:P)*C Complex.I*C ((2*Complex.I)⁻¹)=1:=by
 rw [←map_ofNat C 2,←map_mul,←map_mul,mul_inv_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero),map_one]
lemma ih_half:C Complex.I*C ((2*Complex.I)⁻¹)=(C ((2:ℂ)⁻¹):P):=by
 rw [←map_mul];congr 1;field_simp [Complex.I_ne_zero] <;>ring
lemma II:(C Complex.I:P)*C Complex.I= -1:=by rw [←map_mul,Complex.I_mul_I];simp
lemma pull_push_X(i:A):pull (push (X i))=X i:=by
 rw [push_X]
 by_cases h0:i=0
 · subst i; simp only [invCoord,if_true,map_mul,map_add,pull_C,pull_X,coord,show (1:A)≠0 by decide,ite_false]
   linear_combination X (0:A)*half2
 · by_cases h1:i=1
   · subst i; simp only [invCoord,show (1:A)≠0 by decide,if_false,if_true,map_mul,map_sub,pull_C,pull_X,coord]
     linear_combination X (1:A)*ih2
   · simp [invCoord,h0,h1,pull_X,coord]
lemma push_pull_X(i:A):push (pull (X i))=X i:=by
 rw [pull_X]
 by_cases h0:i=0
 · subst i
   simp only [coord,if_true,map_add,map_mul,push_C,push_X,invCoord,show (1:A)≠0 by decide,ite_false]
   linear_combination X (0:A)*half2+(X (0:A)-X (1:A))*ih_half
 · by_cases h1:i=1
   · subst i
     simp only [coord,show (1:A)≠0 by decide,if_false,if_true,map_sub,map_mul,push_C,push_X,invCoord]
     linear_combination X (1:A)*half2-(X (0:A)-X (1:A))*ih_half
   · simp [coord,h0,h1,push_X,invCoord]
theorem original_inverse(p:P):pull (push p)=p ∧ push (pull p)=p:=by
 have H:pull.comp push=AlgHom.id ℂ P:=by apply MvPolynomial.algHom_ext;intro i;exact pull_push_X i
 have K:push.comp pull=AlgHom.id ℂ P:=by apply MvPolynomial.algHom_ext;intro i;exact push_pull_X i
 exact ⟨congrArg (fun f:P→ₐ[ℂ]P=>f p) H,congrArg (fun f:P→ₐ[ℂ]P=>f p) K⟩
theorem actual_chain(i:A)(p:P):pderiv i (pull p)=∑j:A,pderiv i (coord j)*pull (pderiv j p):=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [pull_C,pderiv_C]
 | add p q hp hq=>simp only [map_add,hp,hq,mul_add,sum_add_distrib]
 | mul_X p k hp=>
   rw [map_mul,pderiv_mul,hp,pull_X]
   simp only [pderiv_mul,map_add,map_mul,pull_X,mul_add,sum_add_distrib]
   have A0:(∑j:A,pderiv i (coord j)*pull (pderiv j p))*coord k=∑j:A,pderiv i (coord j)*(pull (pderiv j p)*coord k):=by rw [sum_mul];apply sum_congr rfl;intro j _;ring
   have B:(∑j:A,pderiv i (coord j)*(pull p*pull (pderiv j (X k))))=pull p*pderiv i (coord k):=by
    rw [sum_eq_single k]
    · simp [pderiv_X_self,mul_comm]
    · intro j _ h;simp [pderiv_X,Pi.single_apply,Ne.symm h]
    · simp
   rw [A0,B]
lemma dcoord(i j:A):pderiv i (coord j)=if i=0 then (if j=0∨j=1 then 1 else 0) else if i=1 then (if j=0 then C Complex.I else if j=1 then -C Complex.I else 0) else if i=j then 1 else 0:=by
 fin_cases i <;> fin_cases j <;> norm_num [coord,pderiv_C_mul,pderiv_X,Pi.single_apply]
lemma d0(p:P):pderiv 0 (pull p)=pull (pderiv 0 p+pderiv 1 p):=by
 rw [actual_chain];simp [dcoord,Fin.sum_univ_succ]
lemma d1(p:P):pderiv 1 (pull p)=C Complex.I*pull (pderiv 0 p-pderiv 1 p):=by
 rw [actual_chain];simp [dcoord,Fin.sum_univ_succ,mul_sub] <;>ring
lemma dt(i:A)(h0:i≠0)(h1:i≠1)(p:P):pderiv i (pull p)=pull (pderiv i p):=by
 rw [actual_chain];simp [dcoord,h0,h1,ite_mul]
#print axioms original_inverse
#print axioms actual_chain
#print axioms d0
#print axioms d1
#print axioms dt
end AdS5CFT4.Protected.PenroseCharge
