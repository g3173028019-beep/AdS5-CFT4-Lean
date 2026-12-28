import AdS5CFT4.Protected.QuarticLoopAdjointProjector
/-! A true single-line commutator on the symmetric adjoint pair
compresses to half the genuine adjoint generator. The factor 1/2
comes from the actual cubic Lie Ward identity, not from a
postulated pair-space Casimir. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open scoped Classical
variable {N:ℕ}

def markedFirst(B:M N):Matrix (PI N) (PI N) ℂ:=
 Matrix.of fun i j=>adjAct B i.1 j.1*(if i.2=j.2 then 1 else 0)

lemma trace_lie_move(B A C:M N):trace (lie B A*C)= -trace (lie B C*A):=by
 simp only [lie,sub_mul,trace_sub]
 rw [trace_mul_cycle B C A,trace_mul_cycle B A C]
 ring

lemma trace_dual_expansion_rev(A:M N)(h:trace A=0):
 (∑i:I N,trace (A*T i)•T (swap i))=A:=by
 rw [←Equiv.sum_comp (swapEquiv N)]
 change (∑i:I N,trace (A*T (swap i))•T (swap (swap i)))=A
 simp only [swap_swap]
 exact trace_dual_expansion A h

lemma marked_embed_entry(B:M N)(i:PI N)(a:I N):
 (markedFirst B*embedD N) i a= -cubic (T a) (lie B (T (swap i.1))) (T (swap i.2)):=by
 rw [Matrix.mul_apply,Fintype.sum_prod_type]
 simp only [markedFirst,embedD,Matrix.of_apply]
 have E(u:I N):(∑v:I N,adjAct B i.1 u*(if i.2=v then 1 else 0)*D a (swap u) (swap v))=
  adjAct B i.1 u*D a (swap u) (swap i.2):=by
  rw [sum_eq_single i.2]
  · simp
  · intro v hv e;simp [Ne.symm e]
  · simp
 have X(u:I N):adjAct B i.1 u= -trace (lie B (T (swap i.1))*T u):=by rw [adj_entry,trace_lie_move]
 simp_rw [E,X]
 have H:=congrArg (fun C:M N=>cubic (T a) C (T (swap i.2)))
   (trace_dual_expansion_rev (lie B (T (swap i.1))) (lie_trace _ _))
 rw [cubic_sum_second] at H
 simp_rw [cubic_smul_second] at H
 simp only [D,neg_mul,sum_neg_distrib]
 rw [H]

theorem read_mark_embed(hN:N≠0)(B:M N):
 readD N*markedFirst B*embedD N=(factor2 N/2)•adjAct B:=by
 rw [Matrix.mul_assoc]
 ext a c
 rw [Matrix.mul_apply,Fintype.sum_prod_type]
 simp only [readD,Matrix.of_apply,marked_embed_entry,mul_neg,sum_neg_distrib]
 change -oneLiePair B (T (swap a)) (T c)=_
 rw [marked_pair_actual hN _ _ _ (T_trace hN _)]
 change -(-(factor2 N/2)*trace (T (swap a)*lie B (T c)))=
   (factor2 N/2)*adjAct B a c
 rw [adj_entry,trace_mul_comm (T (swap a))]
 ring

#print axioms marked_embed_entry
#print axioms read_mark_embed
end AdS5CFT4.Protected.CubicColor
