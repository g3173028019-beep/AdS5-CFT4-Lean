import AdS5CFT4.SUSY.SU2TwoLoopGeneralPairGap
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (joinEight sandwich_gap_trace)
open scoped Classical BigOperators
variable {R:Type*}[CommRing R] {N:ℕ}
lemma sewDual(A B C:Mat N R):
 (∑t:Ix N,trace (A*E (d t)*B*E t*C))=trace B*trace (C*A):=by
 simpa only [Matrix.mul_one] using sandwich_gap_trace A B (1:Mat N R) C
lemma sewRev(A B C:Mat N R):
 (∑t:Ix N,trace (A*E t*B*E (d t)*C))=trace B*trace (C*A):=by
 let D:Ix N≃Ix N:=Equiv.prodComm (Fin N) (Fin N)
 have H:=D.sum_comp (fun t:Ix N=>trace (A*E t*B*E (d t)*C))
 have T:(∑t:Ix N,trace (A*E (d t)*B*E t*C))=∑t:Ix N,trace (A*E t*B*E (d t)*C):=by
   simpa [D,d,Prod.swap] using H
 rw [←T,sewDual]
lemma pow_comm_trace_zero(X Q:Mat N R)(j:ℕ):trace (br X Q*X^j)=0:=by
 rw [trace_br_sew]
 have H:br (X^j) X=0:=by rw [br,←pow_succ,←pow_succ',sub_self]
 rw [H,mul_zero,Matrix.trace_zero]
lemma projectedColor_first(X V:Mat N R)(h:trace X=0):
 (∑t:Ix N,trace (V*E (d t)*X*br X (E t)))=trace (X*X)*trace V:=by
 have T (t:Ix N):trace (V*E (d t)*X*br X (E t))=trace (V*E (d t)*(X*X)*E t*1)-trace (V*E (d t)*X*E t*X):=by
   simp only [br,mul_sub,Matrix.trace_sub,Matrix.mul_assoc,Matrix.mul_one]
 simp_rw [T];rw [sum_sub_distrib,sewDual,sewDual,h,Matrix.one_mul,zero_mul,sub_zero]
lemma projectedColor_third(X V:Mat N R)(h:trace X=0):
 (∑t:Ix N,trace (V*E (d t)*br X (E t)))= -(N:R)*trace (X*V):=by
 have T (t:Ix N):trace (V*E (d t)*br X (E t))=trace (V*E (d t)*X*E t*1)-trace (V*E (d t)*1*E t*X):=by
   simp only [br,mul_sub,Matrix.trace_sub,Matrix.mul_assoc,Matrix.mul_one,Matrix.one_mul]
 simp_rw [T];rw [sum_sub_distrib,sewDual,sewDual,h,zero_mul,zero_sub]
 simp only [Matrix.trace_one,Fintype.card_fin,neg_mul]
lemma projectedColor_sixth(X U:Mat N R)(h:trace X=0):
 (∑t:Ix N,trace (br X (E t)*E (d t)*U))=(N:R)*trace (U*X):=by
 have T (t:Ix N):trace (br X (E t)*E (d t)*U)=trace (X*E t*1*E (d t)*U)-trace (1*E t*X*E (d t)*U):=by
   simp only [br,sub_mul,Matrix.trace_sub,Matrix.mul_assoc,Matrix.mul_one,Matrix.one_mul]
 simp_rw [T];rw [sum_sub_distrib,sewRev,sewRev,h,zero_mul,sub_zero]
 simp only [Matrix.trace_one,Fintype.card_fin]
lemma projectedColor_eighth(X U:Mat N R)(h:trace X=0):
 (∑t:Ix N,trace (br X (E t)*X*E (d t)*U))= -trace (X*X)*trace U:=by
 have T (t:Ix N):trace (br X (E t)*X*E (d t)*U)=trace (X*E t*X*E (d t)*U)-trace (1*E t*(X*X)*E (d t)*U):=by
   simp only [br,sub_mul,Matrix.trace_sub,Matrix.mul_assoc,Matrix.one_mul]
 simp_rw [T];rw [sum_sub_distrib,sewRev,sewRev,h,zero_mul,zero_sub,Matrix.mul_one,neg_mul]
theorem actual_projected_join(X:Mat N R)(h:trace X=0)(j k:ℕ):
 (∑t:Ix N,joinEight (E (d t)) X (br X (E t)) (X^j) (X^k))=
 2*(trace (X*X)*trace (X^j)*trace (X^k)+(N:R)*trace (X*X^j)*trace (X^k*X)):=by
 have A (t:Ix N):trace (br X (E t)*X*(X^j))=0:=by
   rw [Matrix.mul_assoc,←pow_succ'];exact pow_comm_trace_zero X (E t) (j+1)
 have B (t:Ix N):trace (X^k*X*br X (E t))=0:=by
   rw [Matrix.trace_mul_comm,←pow_succ];exact pow_comm_trace_zero X (E t) (k+1)
 have C (t:Ix N):trace (X^k*br X (E t))=0:=by
   rw [Matrix.trace_mul_comm];exact pow_comm_trace_zero X (E t) k
 simp only [joinEight,pow_comm_trace_zero,A,B,C,zero_mul,mul_zero,sub_zero,add_zero]
 simp only [sum_sub_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,
    projectedColor_first _ _ h,projectedColor_third _ _ h,projectedColor_sixth _ _ h,projectedColor_eighth _ _ h]
 rw [Matrix.trace_mul_comm (X^j) X,Matrix.trace_mul_comm (X^k) X]
 ring
#print axioms actual_projected_join
end AdS5CFT4.Protected.TwoLoopBPS
