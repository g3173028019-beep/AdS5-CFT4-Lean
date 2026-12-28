import AdS5CFT4.Protected.GiantJoinedExactInteraction
/-! The exceptional N=2 trace identity really closes the two
determinant-marked states, unlike the larger-rank spectator sector.
This is a selected U(2) holomorphic one-loop result. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative
open scoped Classical

lemma rank_two_adj:adj 2=(Zmat 2).trace•(1:GM 2)-Zmat 2:=by
 unfold adj
 rw [Matrix.adjugate_fin_two]
 apply Matrix.ext
 intro i j
 fin_cases i <;>fin_cases j <;>simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.one_apply,
   Matrix.smul_apply,smul_eq_mul] <;>ring

lemma rank_two_adj_trace:(adj 2).trace=(Zmat 2).trace:=by
 rw [rank_two_adj,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
 norm_num <;>ring

lemma rank_two_AdjDerivative:traceAdjDerivative 2=(1:GM 2):=by
 have H:Zmat 2=(Zmat 2).trace•(1:GM 2)-adj 2:=by rw [rank_two_adj];abel
 have E:(adj 2).trace•adj 2-adj 2*adj 2=giant 2•(1:GM 2):=by
   rw [rank_two_adj_trace]
   calc
    _ = ((Zmat 2).trace•(1:GM 2)-adj 2)*adj 2:=by simp [sub_mul]
    _ = _ := by rw [←H];exact Matrix.mul_adjugate _
 have S:=scaled_traceAdj 2
 rw [E] at S
 apply Matrix.ext
 intro i j
 have F:=congrArg (fun M:GM 2=>M i j) S
 simp only [Matrix.smul_apply,smul_eq_mul] at F
 exact mul_left_cancel₀ (giant_nonzero 2) F

lemma rank_two_CH:Zmat 2*Zmat 2-(Zmat 2).trace•Zmat 2= -(giant 2•(1:GM 2)):=by
 have H:Zmat 2*adj 2=giant 2•(1:GM 2):=Matrix.mul_adjugate _
 rw [←H,rank_two_adj,mul_sub,Matrix.mul_smul,mul_one]
 abel

theorem rank_two_spectator:spectatorJoined 2= -pairState 2:=by
 rw [spectatorJoined,rank_two_AdjDerivative,rank_two_adj_trace,mul_one,pairState,pair_trace]
 have H:((Zmat 2*Zmat 2-(Zmat 2).trace•Zmat 2)*Xmat 2*Xmat 2).trace=
   -(giant 2*(Xmat 2*Xmat 2).trace):=by
    rw [rank_two_CH]
    simp [neg_mul,Matrix.smul_mul,one_mul,Matrix.trace_neg,Matrix.trace_smul,smul_eq_mul]
 simp only [sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc] at H ⊢
 exact H

theorem rank_two_second:oneLoop (joined 2)=8*(joined 2-pairState 2):=by
 rw [actual_second_giant_source,rank_two_spectator]
 norm_num <;>ring

theorem rank_two_eigen_difference:
 oneLoop (pairState 2-joined 2)=12*(pairState 2-joined 2):=by
 rw [oneLoop_sub,actual_giant_pair_join,rank_two_second]
 ring

theorem rank_two_zero_mix:
 oneLoop (pairState 2+pairState 2+joined 2)=0:=by
 rw [oneLoop_add,oneLoop_add,actual_giant_pair_join,rank_two_second]
 ring

theorem rank_two_eigen_nonzero:pairState 2-joined 2≠0:=by
 intro E
 have H:=actual_giant_pair_join 2
 rw [E,mul_zero] at H
 apply not_eigen 1 (by decide)
 refine ⟨0,?_⟩
 simpa [H]

#print axioms rank_two_spectator
#print axioms rank_two_eigen_difference
end AdS5CFT4.Protected.GiantLoop
