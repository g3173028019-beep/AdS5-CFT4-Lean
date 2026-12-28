import AdS5CFT4.Protected.Cubic3333Free
/-! The real finite-color one-loop graph has two cubic pairs with
one commutator on one of the parallel lines. Its reduction is
the actual Lie invariance of the symmetric trace, not a planar
factor or an abstract d-symbol identity assumed in advance. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
variable {N:ℕ}
open scoped Classical

def lie(A B:M N):M N:=A*B-B*A

lemma lie_trace(A B:M N):trace (lie A B)=0:=by
 simp [lie,trace_sub,trace_mul_comm A B]

lemma cubic_last_swap(A B C:M N):cubic A B C=cubic A C B:=by
 rw [cyclic_cubic A B C,symmetric_cubic B C A,←cyclic_cubic A C B]

lemma trace_lie_three(B A C D:M N):
 trace (lie B A*C*D)+trace (A*lie B C*D)+trace (A*C*lie B D)=0:=by
 rw [←trace_add,←trace_add]
 have E:lie B A*C*D+A*lie B C*D+A*C*lie B D=B*(A*C*D)-(A*C*D)*B:=by unfold lie;noncomm_ring
 rw [E,trace_sub,trace_mul_comm B (A*C*D),sub_self]

theorem actual_cubic_lie(B A C D:M N):
 cubic (lie B A) C D+cubic A (lie B C) D+cubic A C (lie B D)=0:=by
 have H:=trace_lie_three B A C D
 have K:=trace_lie_three B C A D
 simp only [cubic,jprod,smul_mul,add_mul,trace_smul,trace_add,smul_eq_mul]
 linear_combination H/2+K/2

def plainPair(A B:M N):ℂ:=∑i:I N,∑j:I N,cubic A (T i) (T j)*cubic B (T (swap i)) (T (swap j))
def oneLiePair(H A B:M N):ℂ:=∑i:I N,∑j:I N,
 cubic A (T i) (T j)*cubic B (lie H (T (swap i))) (T (swap j))

lemma plain_pair_trace(A B:M N):plainPair A B=trace (projected A*projected B):=by
 unfold plainPair
 conv_rhs => simp only [trace,diag_apply,Matrix.mul_apply,projected_entry]
 -- The diagonal row index appears once as the dual transposed edge.
 conv_lhs => rw [←Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))]
 change (∑i:I N,∑j:I N,cubic A (T (swap i)) (T j)*cubic B (T i) (T (swap j)))=_
 apply sum_congr rfl
 intro i hi
 apply sum_congr rfl
 intro j hj
 rw [cubic_last_swap A]

lemma plain_pair_actual(hN:N≠0)(A B:M N)(hA:trace A=0)(hB:trace B=0):
 plainPair A B=factor2 N*trace (A*B):=by
 rw [plain_pair_trace,projected_trace_two hN A B hA hB]
 rfl

lemma one_lie_pair_other(H A B:M N):
 oneLiePair H A B=∑i:I N,∑j:I N,cubic A (T i) (T j)*cubic B (T (swap i)) (lie H (T (swap j))):=by
 unfold oneLiePair
 rw [sum_comm]
 apply sum_congr rfl
 intro i hi
 apply sum_congr rfl
 intro j hj
 rw [cubic_last_swap A (T j) (T i),cubic_last_swap B]

theorem marked_pair_actual(hN:N≠0)(H A B:M N)(hA:trace A=0):
 oneLiePair H A B=-(factor2 N/2)*trace (A*lie H B):=by
 have E:plainPair A (lie H B)+oneLiePair H A B+oneLiePair H A B=0:=by
  nth_rw 2 [one_lie_pair_other H A B]
  unfold plainPair oneLiePair
  rw [←sum_add_distrib,←sum_add_distrib]
  calc
   _ = ∑i:I N,∑j:I N,cubic A (T i) (T j)*(cubic (lie H B) (T (swap i)) (T (swap j))+
      cubic B (lie H (T (swap i))) (T (swap j))+cubic B (T (swap i)) (lie H (T (swap j)))) := by
    apply sum_congr rfl;intro i hi
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro j hj;ring
   _=0:=by simp [actual_cubic_lie]
 rw [plain_pair_actual hN _ _ hA (lie_trace H B)] at E
 linear_combination E/2

#print axioms actual_cubic_lie
#print axioms marked_pair_actual
end AdS5CFT4.Protected.CubicColor
