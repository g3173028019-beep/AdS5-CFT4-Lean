import AdS5CFT4.Protected.BKSPurePairJointMark
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (joinEight)
open scoped Classical BigOperators
variable {N:ℕ}
def bksProtectedGap(N:ℕ)(b:Fin 2)(j k:ℕ):Poly 2 N:=trace (S b*S b)*trace ((S b)^j)*trace ((S b)^k)+(N:Poly 2 N)*trace (S b*(S b)^j)*trace ((S b)^k*S b)
lemma bks_joint_join_projector(e:Ix N)(B C U V:Mat N (Poly 2 N)):
 (∑f:Ix N,MvPolynomial.C (literalColorProj e.1 e.2 f.1 f.2)*joinEight (E (d f)) B C U V)=joinEight (E (d e)) B C U V:=
 actual_bks_projector_linear e (joinFirstLinear B C U V) (join_first_one B C U V)
theorem actual_bks_joint_join_mean(hN:2≤N)(a b:Fin 2)(h:a≠b)(p q j k:ℕ):
 Gaussian.inner (pureTrace N a (q+1)*pureTrace N b p) (joinEight ((S a)^q) (S b) (br (S b) (S a)) ((S b)^j) ((S b)^k))=
 (2*Gaussian.inner (pureTrace N a (q+1)) (pureTrace N a (q+1))/((N:ℂ)^2-1))*Gaussian.inner (pureTrace N b p) (bksProtectedGap N b j k):=by
 rw [actual_cubic_gap_expand]
 have H:=actual_bks_joint_mark_sum hN a b h p q (fun e f=>bksOneJoin N j k e f)
 simp only [bksTag_oneJoin] at H
 rw [H]
 simp_rw [bks_joint_join_projector]
 rw [actual_projected_join (S b) (S_trace (by omega:0<N) b) j k]
 change (_/((N:ℂ)^2-1))*Gaussian.inner (pureTrace N b p) (2*bksProtectedGap N b j k)=_
 have T:(2:Poly 2 N)=C (2:ℂ):=by exact (map_natCast (C:ℂ→+*Poly 2 N) 2).symm
 rw [T,inner_const_mul_actual_right]
 ring
#print axioms actual_bks_joint_join_mean
end AdS5CFT4.Protected.TwoLoopBPS
