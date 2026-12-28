import AdS5CFT4.Protected.IndependentLightGaussianLinear
import Mathlib.LinearAlgebra.Matrix.Trace
/-! A true independent Gaussian adjoint sewn to a fixed
arbitrary complex color matrix. All central subtractions
are exact before any large-rank limit. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open Finset MeasureTheory Gaussian
open scoped Classical ComplexConjugate
variable {n:ℕ}
abbrev M(n:ℕ):=Matrix (Fin n) (Fin n) ℂ
def L(A:M n)(i j:Fin n)(e:Fin n×Fin n):ℂ:=if e.2=j then A i e.1 else 0
def R(A:M n)(i j:Fin n)(e:Fin n×Fin n):ℂ:=if e.1=i then A e.2 j else 0
def light(x:Fin n×Fin n→ℂ):M n:=fun i j=>x (i,j)

lemma left_eval(A:M n)(i j:Fin n)(x:Fin n×Fin n→ℂ):
 packet (L A i j) x=(A*light x) i j:=by
 simp [packet,L,light,Fintype.sum_prod_type,Matrix.mul_apply,ite_mul]
lemma right_eval(A:M n)(i j:Fin n)(x:Fin n×Fin n→ℂ):
 packet (R A i j) x=(light x*A) i j:=by
 simp [packet,R,light,Fintype.sum_prod_type,Matrix.mul_apply,ite_mul,mul_comm]
lemma packet_sub(c d:Fin n×Fin n→ℂ)(x:Fin n×Fin n→ℂ):
 packet (fun e=>c e-d e) x=packet c x-packet d x:=by
 simp [packet,sub_mul,sum_sub_distrib]

lemma ll(A:M n)(i j:Fin n):
 (∑e,conj (L A i j e)*L A i j e)=∑a,conj (A i a)*A i a:=by
 simp [L,Fintype.sum_prod_type,apply_ite]
lemma rr(A:M n)(i j:Fin n):
 (∑e,conj (R A i j e)*R A i j e)=∑b,conj (A b j)*A b j:=by
 simp [R,Fintype.sum_prod_type,apply_ite]
lemma lr(A:M n)(i j:Fin n):
 (∑e,conj (L A i j e)*R A i j e)=conj (A i i)*A j j:=by
 simp [L,R,Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite]
lemma rl(A:M n)(i j:Fin n):
 (∑e,conj (R A i j e)*L A i j e)=conj (A j j)*A i i:=by
 simp [L,R,Fintype.sum_prod_type,apply_ite,ite_mul,mul_ite]

def entry(A:M n)(i j:Fin n)(x:Fin n×Fin n→ℂ):ℂ:=
 (A*light x-light x*A) i j

theorem actual_entry(A:M n)(i j:Fin n):
 Integrable (fun x=>conj (entry A i j x)*entry A i j x) (ensemble (Fin n×Fin n)) ∧
 (∫x,conj (entry A i j x)*entry A i j x ∂ensemble (Fin n×Fin n))=
 (∑a,conj (A i a)*A i a)+(∑b,conj (A b j)*A b j)-
 conj (A i i)*A j j-conj (A j j)*A i i:=by
 have H:=actual_packet_pair (fun e=>L A i j e-R A i j e) (fun e=>L A i j e-R A i j e)
 simp_rw [packet_sub,left_eval,right_eval,←Matrix.sub_apply] at H
 refine ⟨H.1,?_⟩
 simp only [entry]
 rw [H.2]
 simp only [map_sub,sub_mul,mul_sub,sum_sub_distrib,ll,rr,lr,rl]
 ring

#print axioms actual_entry
end AdS5CFT4.Protected.IndependentLight
