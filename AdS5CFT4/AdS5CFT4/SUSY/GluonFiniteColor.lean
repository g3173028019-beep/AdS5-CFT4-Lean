import AdS5CFT4.SUSY.GluonCollinearTable
import AdS5CFT4.SUSY.SL2FiniteSpinTwoDouble
/-! Beisert hep-th/0307015 Eq.(2.16),(2.22) applied to
the actual measured gluon collinear density (2.24). Reuse
the already proven arbitrary finite-color coordinate cuts
of a projected matrix product; replace only the density
from the real oscillator angular action. This source is
H = δD/(gYM²N/8π²), with no planar truncation. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.GluonCollinear
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def Hg{N:ℕ}(F:Poly 3 N):Poly 3 N:=
 (-(1/(2*(N:ℂ)))) • ∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,∑d:Fin 3,density a b c d • V a b c d F
def gs{A:Type*}[AddCommMonoid A][Module ℂ A](i j:Fin 3)(f:Fin 3→Fin 3→A):A:=
 ∑a:Fin 3,∑b:Fin 3,density a b i j • f a b
lemma gselect{A:Type*}[AddCommMonoid A][Module ℂ A](i j:Fin 3)(f:Fin 3→Fin 3→A):
 (∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,∑d:Fin 3,density a b c d • (δ c i • δ d j • f a b))=gs i j f:=by
 have H(a b c:Fin 3):(∑d:Fin 3,density a b c d • (δ c i • δ d j • f a b))=
   if c=i then density a b i j • f a b else 0:=by
   by_cases C:c=i
   · subst c;simp [δ,ite_smul,smul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
   · simp [δ,C]
 simp_rw [H]
 simp [gs]
def gj{N:ℕ}(i j:Fin 3)(X Y:Mat N (Poly 3 N)):Poly 3 N:=gs i j (fun a b=>splitRead a b X Y)
def gk{N:ℕ}(i j:Fin 3)(X Y:Mat N (Poly 3 N)):Poly 3 N:=gs i j (fun a b=>joinRead a b X Y)
lemma gj_flip{N:ℕ}(i j:Fin 3)(X Y:Mat N (Poly 3 N)):
 gj i j X Y=gj j i Y X:=by
 unfold gj gs
 rw [Finset.sum_comm]
 have E(a b:Fin 3):density b a i j • splitRead b a X Y=density a b j i • splitRead a b Y X:=by
   rw [density_spin_swap b a i j,split_flip b a X Y]
 simp_rw [E]
lemma gk_flip{N:ℕ}(i j:Fin 3)(X Y:Mat N (Poly 3 N)):
 gk i j X Y=gk j i Y X:=by
 unfold gk gs
 rw [Finset.sum_comm]
 have E(a b:Fin 3):density b a i j • joinRead b a X Y=density a b j i • joinRead a b Y X:=by
   rw [density_spin_swap b a i j]
   unfold joinRead;rw [Matrix.trace_mul_comm]
 simp_rw [E]
def gcut{N:ℕ}(i j k l:Fin 3):Poly 3 N:=
 gj i j 1 (S k*S l)+gj i k (S j) (S l)+gj i l (S j*S k) 1
lemma Hg_single_ordered(N:ℕ)(i j k l:Fin 3):
 Hg (T4 N i j k l)=(-(1/(2*(N:ℂ)))) •
 (gcut i j k l+gcut j k l i+gcut k l i j+gcut l i j k):=by
 simp only [Hg,actual_trace4_cuts,cutRead,smul_add,Finset.sum_add_distrib,gselect,gcut,gj]
theorem Hg_single(N:ℕ)(i j k l:Fin 3):
 Hg (T4 N i j k l)=(-(1/(N:ℂ))) •
 (gj i j 1 (S k*S l)+gj i k (S j) (S l)+gj i l (S j*S k) 1+
  gj j k 1 (S l*S i)+gj j l (S k) (S i)+gj k l 1 (S i*S j)):=by
 rw [Hg_single_ordered]
 unfold gcut
 rw [gj_flip j i (S k*S l) 1,gj_flip k i (S l) (S j),gj_flip k j (S l*S i) 1,
   gj_flip l j (S i) (S k),gj_flip l k (S i*S j) 1,gj_flip l i 1 (S j*S k)]
 module
lemma gs_mulR{N:ℕ}(i j:Fin 3)(f:Fin 3→Fin 3→Poly 3 N)(P:Poly 3 N):
 gs i j (fun a b=>f a b*P)=gs i j f*P:=by simp only [gs,smul_mul_assoc,Finset.sum_mul]
lemma gs_mulL{N:ℕ}(i j:Fin 3)(f:Fin 3→Fin 3→Poly 3 N)(P:Poly 3 N):
 gs i j (fun a b=>P*f a b)=P*gs i j f:=by simp only [gs,mul_smul_comm,Finset.mul_sum]
def gcut22{N:ℕ}(i j k l:Fin 3):Poly 3 N:=
 gk i k (S j) (S l)+gk i l (S j) (S k)+gk j k (S i) (S l)+gk j l (S i) (S k)
lemma Hg_double_ordered(N:ℕ)(i j k l:Fin 3):
 Hg (T22 N i j k l)=(-(1/(2*(N:ℂ)))) •
 ((gj i j 1 1+gj j i 1 1)*T2 N k l+
 T2 N i j*(gj k l 1 1+gj l k 1 1)+gcut22 i j k l+gcut22 k l i j):=by
 unfold Hg
 simp only [actual_double_trace_cuts,actual_trace2_cut,joinCut,add_smul,smul_add,←smul_smul,add_mul,mul_add,
  smul_mul_assoc,mul_smul_comm,Finset.sum_add_distrib,gselect,gs_mulR,gs_mulL,gj,gk,gcut22]
theorem Hg_double{N:ℕ}(hN:0<N)(i j k l:Fin 3):
 Hg (T22 N i j k l)=(-(1/(N:ℂ))) •
 (gj i j 1 1*T2 N k l+T2 N i j*gj k l 1 1+gcut22 i j k l):=by
 rw [Hg_double_ordered]
 rw [gj_flip j i 1 (1:Mat N (Poly 3 N)),gj_flip l k 1 (1:Mat N (Poly 3 N))]
 unfold gcut22
 rw [gk_flip k i (S l) (S j),gk_flip k j (S l) (S i),gk_flip l i (S k) (S j),gk_flip l j (S k) (S i)]
 simp only [add_mul,mul_add,smul_add]
 match_scalars <;>field_simp <;>ring
#print axioms Hg_single
#print axioms Hg_double
end AdS5CFT4.SUSY.GluonCollinear
