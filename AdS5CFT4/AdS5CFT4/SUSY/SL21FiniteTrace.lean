import AdS5CFT4.SUSY.SL21FiniteDensity
import AdS5CFT4.SUSY.SL2FiniteHamiltonDouble
/-! Reuse the *same* checked actual matrix-entry derivative cuts
and polynomial color sewings, using the distinct physical
SL(2|1) spin density. This is the one-odd restriction of the
spin-bit color lift, with the actual exterior embedding above.
No all-fermion multi-trace signs are inferred from it. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite hiding H spinSum
set_option backward.isDefEq.respectTransparency false
def H{N:ℕ}(P:Poly 4 N):Poly 4 N:=
 (-(1/(2*(N:ℂ)))) • ∑a:Fin 4,∑b:Fin 4,∑c:Fin 4,∑d:Fin 4,
   h a b c d • V a b c d P
lemma cut_spinSelect{A:Type*}[AddCommMonoid A][Module ℂ A](i j:Fin 4)(f:Fin 4→Fin 4→A):
 (∑a:Fin 4,∑b:Fin 4,∑c:Fin 4,∑e:Fin 4,
 h a b c e • (δ c i • (δ e j • f a b)))=spinSum i j f:=by
 have E(a b c:Fin 4):
  (∑e:Fin 4,h a b c e • (δ c i • (δ e j • f a b)))=
    if c=i then h a b i j • f a b else 0:=by
  by_cases C:c=i
  · subst c;simp [δ,ite_smul,smul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  · simp [δ,C]
 simp_rw [E]
 simp [spinSum]
def JS{N:ℕ}(i j:Fin 4)(X Y:Mat N (Poly 4 N)):Poly 4 N:=
 spinSum i j (fun a b=>splitRead a b X Y)
def JJ{N:ℕ}(i j:Fin 4)(X Y:Mat N (Poly 4 N)):Poly 4 N:=
 spinSum i j (fun a b=>joinRead a b X Y)
lemma JS_flip{N:ℕ}(i j:Fin 4)(X Y:Mat N (Poly 4 N)):JS i j X Y=JS j i Y X:=by
 unfold JS spinSum
 rw [Finset.sum_comm]
 have E(a b:Fin 4):h b a i j • splitRead b a X Y=h a b j i • splitRead a b Y X:=by
  rw [actual_flip b a i j,split_flip b a X Y]
 simp_rw [E]
lemma JJ_flip{N:ℕ}(i j:Fin 4)(X Y:Mat N (Poly 4 N)):JJ i j X Y=JJ j i Y X:=by
 unfold JJ spinSum
 rw [Finset.sum_comm]
 have E(a b:Fin 4):h b a i j • joinRead b a X Y=h a b j i • joinRead a b Y X:=by
  rw [actual_flip b a i j]
  unfold joinRead
  rw [Matrix.trace_mul_comm]
 simp_rw [E]
def S3{N:ℕ}(i j k l:Fin 4):Poly 4 N:=
 JS i j 1 (S k*S l)+JS i k (S j) (S l)+JS i l (S j*S k) 1
theorem H_single_ordered(N:ℕ)(i j k l:Fin 4):
 H (T4 N i j k l)=(-(1/(2*(N:ℂ)))) •
   (S3 i j k l+S3 j k l i+S3 k l i j+S3 l i j k):=by
 simp only [H,actual_trace4_cuts,cutRead,smul_add,Finset.sum_add_distrib,cut_spinSelect,S3,JS]
theorem H_single(N:ℕ)(i j k l:Fin 4):
 H (T4 N i j k l)=(-(1/(N:ℂ))) •
  (JS i j 1 (S k*S l)+JS i k (S j) (S l)+JS i l (S j*S k) 1+
   JS j k 1 (S l*S i)+JS j l (S k) (S i)+JS k l 1 (S i*S j)):=by
 rw [H_single_ordered]
 unfold S3
 rw [JS_flip j i (S k*S l) 1,JS_flip k i (S l) (S j),
  JS_flip k j (S l*S i) 1,JS_flip l j (S i) (S k),JS_flip l k (S i*S j) 1,JS_flip l i 1 (S j*S k)]
 module
lemma spinR{N:ℕ}(i j:Fin 4)(f:Fin 4→Fin 4→Poly 4 N)(P:Poly 4 N):
 spinSum i j (fun a b=>f a b*P)=spinSum i j f*P:=by
 simp only [spinSum,smul_mul_assoc,Finset.sum_mul]
lemma spinL{N:ℕ}(i j:Fin 4)(f:Fin 4→Fin 4→Poly 4 N)(P:Poly 4 N):
 spinSum i j (fun a b=>P*f a b)=P*spinSum i j f:=by
 simp only [spinSum,mul_smul_comm,Finset.mul_sum]
def CJ{N:ℕ}(i j k l:Fin 4):Poly 4 N:=
 JJ i k (S j) (S l)+JJ i l (S j) (S k)+JJ j k (S i) (S l)+JJ j l (S i) (S k)
theorem H_double_ordered(N:ℕ)(i j k l:Fin 4):
 H (T22 N i j k l)=(-(1/(2*(N:ℂ)))) •
 ((JS i j 1 1+JS j i 1 1)*T2 N k l+T2 N i j*(JS k l 1 1+JS l k 1 1)+CJ i j k l+CJ k l i j):=by
 unfold H
 simp only [actual_double_trace_cuts,actual_trace2_cut,joinCut,add_smul,smul_add,←smul_smul,
   add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Finset.sum_add_distrib,cut_spinSelect,
   spinR,spinL,JS,JJ,CJ]
theorem H_double(N:ℕ)(i j k l:Fin 4):
 H (T22 N i j k l)=(-(1/(N:ℂ))) •
 (JS i j 1 1*T2 N k l+T2 N i j*JS k l 1 1+CJ i j k l):=by
 rw [H_double_ordered]
 rw [JS_flip j i 1 (1:Mat N (Poly 4 N)),JS_flip l k 1 (1:Mat N (Poly 4 N))]
 unfold CJ
 rw [JJ_flip k i (S l) (S j),JJ_flip k j (S l) (S i),JJ_flip l i (S k) (S j),JJ_flip l j (S k) (S i)]
 simp only [add_mul,mul_add,smul_add]
 match_scalars<;>field_simp<;>ring
#print axioms H_single
#print axioms H_double
end AdS5CFT4.SUSY.SL21Finite
