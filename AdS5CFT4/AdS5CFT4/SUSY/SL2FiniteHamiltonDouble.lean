import AdS5CFT4.SUSY.SL2FiniteHamiltonTrace4
import AdS5CFT4.SUSY.SL2FiniteDoubleDeriv
/-! Sum the actual finite-color one-loop source on a double
trace. Cross-trace derivatives produce a genuine JOIN term
rather than a disconnected planar approximation. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
def J22{K N:ℕ}(i j:Fin K)(X Y:Mat N (Poly K N)):Poly K N:=
 spinSum i j (fun a b=>joinRead a b X Y)
lemma J22_flip{K N:ℕ}(i j:Fin K)(X Y:Mat N (Poly K N)):
 J22 i j X Y=J22 j i Y X:=by
 unfold J22 spinSum
 rw [Finset.sum_comm]
 have E(a b:Fin K):VH b a i j • joinRead b a X Y=VH a b j i • joinRead a b Y X:=by
  rw [VH_reflect a b j i]
  unfold joinRead
  rw [Matrix.trace_mul_comm]
 simp_rw [E]
lemma spinSum_mulR{K N:ℕ}(i j:Fin K)(f:Fin K→Fin K→Poly K N)(P:Poly K N):
 spinSum i j (fun a b=>f a b*P)=spinSum i j f*P:=by
 simp only [spinSum,smul_mul_assoc,Finset.sum_mul]
lemma spinSum_mulL{K N:ℕ}(i j:Fin K)(f:Fin K→Fin K→Poly K N)(P:Poly K N):
 spinSum i j (fun a b=>P*f a b)=P*spinSum i j f:=by
 simp only [spinSum,mul_smul_comm,Finset.mul_sum]
def cuts22{K N:ℕ}(i j k l:Fin K):Poly K N:=
 J22 i k (S j) (S l)+J22 i l (S j) (S k)+
 J22 j k (S i) (S l)+J22 j l (S i) (S k)
lemma H_double_ordered{K:ℕ}(N:ℕ)(i j k l:Fin K):
 H (T22 N i j k l)=(-(1/(2*(N:ℂ)))) •
 ((J4 i j 1 1+J4 j i 1 1)*T2 N k l+
 T2 N i j*(J4 k l 1 1+J4 l k 1 1)+
 cuts22 i j k l+cuts22 k l i j):=by
 unfold H
 simp only [actual_double_trace_cuts,actual_trace2_cut,joinCut,add_smul,smul_add,←smul_smul,
   add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Finset.sum_add_distrib,select_spins,
   spinSum_mulR,spinSum_mulL,J4,J22,cuts22]
theorem H_double_unordered{K:ℕ}{N:ℕ}(hN:0<N)(i j k l:Fin K):
 H (T22 N i j k l)=(-(1/(N:ℂ))) •
 (J4 i j 1 1*T2 N k l+T2 N i j*J4 k l 1 1+cuts22 i j k l):=by
 rw [H_double_ordered]
 rw [J4_flip j i 1 (1:Mat N (Poly K N)),J4_flip l k 1 (1:Mat N (Poly K N))]
 unfold cuts22
 rw [J22_flip k i (S l) (S j),J22_flip k j (S l) (S i),
  J22_flip l i (S k) (S j),J22_flip l j (S k) (S i)]
 simp only [add_mul,mul_add,smul_add]
 match_scalars <;>field_simp <;>ring
#print axioms H_double_ordered
#print axioms H_double_unordered
end AdS5CFT4.SUSY.SL2Finite
