import AdS5CFT4.Protected.BKSPurePairJointJoin
import AdS5CFT4.Protected.BKSPurePairJointQuad
import AdS5CFT4.Protected.TwoLoopBPSProductD4
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2 D4 joinEight)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_right inner_add_right inner_sub_right)
open scoped Classical BigOperators
variable {N:ℕ}
def bksTraceNorm(N:ℕ)(a:Fin 2)(p:ℕ):ℂ:=Gaussian.inner (pureTrace N a p) (pureTrace N a p)
def bksCutGram(N:ℕ)(a:Fin 2)(k:ℕ):ℂ:=∑j∈range (k+1),Gaussian.inner (pureTrace N a (k+2)) (bksProtectedGap N a j (k-j))
lemma bks_inner_neg_right(F G:Poly 2 N):Gaussian.inner F (-G)= -Gaussian.inner F G:=by
 have E:-G=C (-1:ℂ)*G:=by simp
 rw [E,inner_const_mul_actual_right];ring
lemma bks_inner_two(F G:Poly 2 N):Gaussian.inner F (2*G)=2*Gaussian.inner F G:=by
 have E:(2:Poly 2 N)=C (2:ℂ):=(map_natCast (C:ℂ→+*Poly 2 N) 2).symm
 rw [E,inner_const_mul_actual_right]
lemma bks_inner_fourN(F G:Poly 2 N):Gaussian.inner F (4*(N:Poly 2 N)*G)=4*(N:ℂ)*Gaussian.inner F G:=by
 have E:4*(N:Poly 2 N)=C (4*(N:ℂ)):=by simp only [map_mul,map_ofNat,map_natCast]
 rw [E,inner_const_mul_actual_right]
theorem actual_bks_purePair_norm(N k l:ℕ):Gaussian.inner (purePair N (0:Fin 2) 1 k l) (purePair N 0 1 k l)=bksTraceNorm N 0 (k+2)*bksTraceNorm N 1 (l+2):=by
 have H:=actual_bks_sep_tagged (0:Fin 2) 1 (by decide) (bksOneTrace N (k+2)) (bksOneTrace N (k+2)) (bksOneTrace N (l+2)) (bksOneTrace N (l+2))
 simpa only [purePair,bksTag_oneTrace,bksTraceNorm] using H
theorem actual_bks_purePair_left_mean(hN:2≤N)(k l:ℕ):Gaussian.inner (purePair N (0:Fin 2) 1 k l) (purePairLeft 0 1 k l)=
 (2*bksTraceNorm N 1 (l+2)/((N:ℂ)^2-1))*bksCutGram N 0 k:=by
 unfold purePairLeft purePair
 have J(j:ℕ):Gaussian.inner (pureTrace N (0:Fin 2) (k+2)*pureTrace N 1 (l+2)) (joinEight ((S 1)^(l+1)) (S 0) (br (S 0) (S 1)) ((S 0)^j) ((S 0)^(k-j)))=(2*bksTraceNorm N 1 (l+2)/((N:ℂ)^2-1))*Gaussian.inner (pureTrace N (0:Fin 2) (k+2)) (bksProtectedGap N 0 j (k-j)):=by
   rw [mul_comm (pureTrace N (0:Fin 2) (k+2)) (pureTrace N 1 (l+2))]
   exact actual_bks_joint_join_mean hN 1 0 (by decide) (k+2) (l+1) j (k-j)
 simp_rw [inner_sum_right,J,←mul_sum]
 rfl
theorem actual_bks_purePair_right_mean(hN:2≤N)(k l:ℕ):Gaussian.inner (purePair N (0:Fin 2) 1 k l) (purePairRight 0 1 k l)=
 (-2*bksTraceNorm N 0 (k+2)/((N:ℂ)^2-1))*bksCutGram N 1 l:=by
 unfold purePairRight purePair
 have T(j:ℕ):joinEight ((S (N:=N) (0:Fin 2))^(k+1)) (S 1) (br (S 0) (S 1)) ((S 1)^j) ((S 1)^(l-j))= -joinEight ((S 0)^(k+1)) (S 1) (br (S 1) (S 0)) ((S 1)^j) ((S 1)^(l-j)):=by
   have E:br (S (N:=N) (0:Fin 2)) (S 1)= -br (S 1) (S 0):=by unfold br;abel
   rw [E]
   change joinThirdLinear ((S (N:=N) (0:Fin 2))^(k+1)) (S 1) ((S 1)^j) ((S 1)^(l-j)) (-br (S 1) (S 0))=_
   rw [map_neg];rfl
 have J(j:ℕ):Gaussian.inner (pureTrace N (0:Fin 2) (k+2)*pureTrace N 1 (l+2)) (joinEight ((S 0)^(k+1)) (S 1) (br (S 0) (S 1)) ((S 1)^j) ((S 1)^(l-j)))=(-2*bksTraceNorm N 0 (k+2)/((N:ℂ)^2-1))*Gaussian.inner (pureTrace N (1:Fin 2) (l+2)) (bksProtectedGap N 1 j (l-j)):=by
   rw [T,bks_inner_neg_right,actual_bks_joint_join_mean hN 0 1 (by decide) (l+2) (k+1) j (l-j)]
   unfold bksTraceNorm;ring
 simp_rw [inner_sum_right,J,←mul_sum]
 rfl
theorem actual_bks_purePair_quad_mean(hN:2≤N)(k l:ℕ):Gaussian.inner (purePair N (0:Fin 2) 1 k l) (purePairQuadratic 0 1 k l)=
 (-2*(N:ℂ)*bksTraceNorm N 1 (l+2)/((N:ℂ)^2-1))*bksTraceNorm N 0 (k+2):=by
 unfold purePair purePairQuadratic
 rw [mul_comm (pureTrace N (0:Fin 2) (k+2)) (pureTrace N 1 (l+2))]
 exact actual_bks_joint_quad_mean hN 1 0 (by decide) (k+2) (l+1) (k+1)
theorem actual_bks_D2_measured(hN:2≤N)(k l:ℕ):Gaussian.inner (purePair N (0:Fin 2) 1 k l) (D2 0 1 (purePair N 0 1 k l))=
 4*(N:ℂ)*(purePairCharge k l:ℂ)/((N:ℂ)^2-1)*bksTraceNorm N 0 (k+2)*bksTraceNorm N 1 (l+2):=by
 rw [actual_pure_pair_D2,inner_nsmul_actual_right]
 have E:(-2:Poly 2 N)=C (-2:ℂ):=by simp only [map_neg,map_ofNat]
 rw [E,inner_const_mul_actual_right,actual_bks_purePair_quad_mean hN]
 ring
theorem actual_bks_D4_measured(hN:2≤N)(k l:ℕ):Gaussian.inner (purePair N (0:Fin 2) 1 k l) (D4 (purePair N 0 1 k l))=
 -4*(purePairCharge k l:ℂ)/((N:ℂ)^2-1)*(bksTraceNorm N 1 (l+2)*bksCutGram N 0 k+bksTraceNorm N 0 (k+2)*bksCutGram N 1 l+2*(N:ℂ)^2*bksTraceNorm N 0 (k+2)*bksTraceNorm N 1 (l+2)):=by
 rw [actual_pure_pair_D4,inner_nsmul_actual_right,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,bks_inner_two,bks_inner_two,bks_inner_fourN,actual_bks_purePair_left_mean hN,actual_bks_purePair_right_mean hN,actual_bks_purePair_quad_mean hN]
 ring
theorem actual_bks_D4_normalized(hN:2≤N)(k l:ℕ)(A:bksTraceNorm N 0 (k+2)≠0)(B:bksTraceNorm N 1 (l+2)≠0):
 Gaussian.inner (purePair N (0:Fin 2) 1 k l) (D4 (purePair N 0 1 k l))/Gaussian.inner (purePair N (0:Fin 2) 1 k l) (purePair N (0:Fin 2) 1 k l)=
 -4*(purePairCharge k l:ℂ)/((N:ℂ)^2-1)*(bksCutGram N 0 k/bksTraceNorm N 0 (k+2)+bksCutGram N 1 l/bksTraceNorm N 1 (l+2)+2*(N:ℂ)^2):=by
 rw [actual_bks_D4_measured hN,actual_bks_purePair_norm]
 apply (div_eq_iff (mul_ne_zero A B)).2
 have E:(bksCutGram N 0 k/bksTraceNorm N 0 (k+2)+bksCutGram N 1 l/bksTraceNorm N 1 (l+2)+2*(N:ℂ)^2)*(bksTraceNorm N 0 (k+2)*bksTraceNorm N 1 (l+2))=bksTraceNorm N 1 (l+2)*bksCutGram N 0 k+bksTraceNorm N 0 (k+2)*bksCutGram N 1 l+2*(N:ℂ)^2*bksTraceNorm N 0 (k+2)*bksTraceNorm N 1 (l+2):=by field_simp [A,B] <;> ring
 calc
  _=-4*(purePairCharge k l:ℂ)/((N:ℂ)^2-1)*((bksCutGram N 0 k/bksTraceNorm N 0 (k+2)+bksCutGram N 1 l/bksTraceNorm N 1 (l+2)+2*(N:ℂ)^2)*(bksTraceNorm N 0 (k+2)*bksTraceNorm N 1 (l+2))):=by rw [E]
  _=_:=by ring
#print axioms actual_bks_purePair_norm
#print axioms actual_bks_D2_measured
#print axioms actual_bks_D4_measured
#print axioms actual_bks_D4_normalized
end AdS5CFT4.Protected.TwoLoopBPS
