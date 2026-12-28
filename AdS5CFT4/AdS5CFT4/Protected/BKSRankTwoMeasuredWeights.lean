import AdS5CFT4.Protected.BKSRankTwoNewtonMoment
import AdS5CFT4.Protected.BKSRankTwoNewtonEigen
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open MvPolynomial Finset
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right inner_conj)
open scoped Classical ComplexConjugate BigOperators
def rank2SourceWeight(p q:ℕ)(c:Fin (min p q+1)→ℂ)(i:Fin (min p q+1)):ℂ:=conj (c i)*c i*Gaussian.inner (rank2Tower p q 0 i) (rank2Tower p q 0 i)/rank2SourceNorm p q
theorem actual_rank2_Newton_packet_pair(p q m:ℕ)(c:Fin (min p q+1)→ℂ)(h:invPull 2 (rank2Source p q)=∑i,C (c i)*rank2Tower p q 0 i):
 Gaussian.inner (invPull 2 (rank2Source p q)) (rank2Newton p q m)=∑i,conj (c i)*c i*rank2NewtonFactor p q m i*Gaussian.inner (rank2Tower p q 0 i) (rank2Tower p q 0 i):=by
 rw [h,actual_rank2_Newton_eigenExpansion p q m c h,inner_sum_left]
 apply sum_congr rfl;intro i _
 rw [inner_sum_right]
 simp_rw [rank2_inner_constL,inner_const_mul_actual_right]
 rw [sum_eq_single i]
 · ring
 · intro j _ hj;simp [actual_rank2_tower_orthogonal p q i j hj.symm]
 · simp
theorem actual_rank2_weight_moments(p q m:ℕ)(hm:m≤min p q)(c:Fin (min p q+1)→ℂ)(h:invPull 2 (rank2Source p q)=∑i,C (c i)*rank2Tower p q 0 i):
 (∑i,rank2SourceWeight p q c i*rank2NewtonFactor p q m i)=rank2NewtonCoeff p q m*rank2BetaMoment m:=by
 rw [←actual_rank2_Newton_moment p q m hm,actual_rank2_Newton_packet_pair p q m c h,sum_div]
 apply sum_congr rfl;intro i _;unfold rank2SourceWeight
 simp only [div_eq_mul_inv];ring
lemma rank2_self_real(F:Poly 2 2):Gaussian.inner F F=((Gaussian.inner F F).re:ℂ):=by
 have H:=congrArg Complex.im (inner_conj F F)
 simp only [Complex.conj_im] at H
 have Z:(Gaussian.inner F F).im=0:=by linarith
 apply Complex.ext <;>simp [Z]
lemma rank2_sourceNorm_real(p q:ℕ):rank2SourceNorm p q=((rank2SourceNorm p q).re:ℂ):=rank2_self_real _
lemma rank2_sourceNorm_positive(p q:ℕ):0<(rank2SourceNorm p q).re:=by
 rw [rank2SourceNorm,actual_rank2_Gram_source_norm]
 simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
 exact mul_pos (by exact_mod_cast Nat.factorial_pos (2*p+1)) (by exact_mod_cast Nat.factorial_pos (2*q+1))
theorem actual_rank2_weight_nonneg(p q:ℕ)(c:Fin (min p q+1)→ℂ)(i:Fin (min p q+1)):
 ∃w:ℝ,0≤w∧rank2SourceWeight p q c i=(w:ℂ):=by
 let F:=rank2Tower p q 0 i
 refine ⟨‖c i‖^2*(Gaussian.inner F F).re/(rank2SourceNorm p q).re,?_,?_⟩
 · exact div_nonneg (mul_nonneg (sq_nonneg _) (AdS5CFT4.Perturbative.HolomorphicFterm.gaussian_nonneg F)) (rank2_sourceNorm_positive p q).le
 · unfold rank2SourceWeight
   change conj (c i)*c i*Gaussian.inner F F/rank2SourceNorm p q=_
   rw [mul_comm (conj (c i)) (c i),Complex.mul_conj',rank2_self_real F,rank2_sourceNorm_real p q]
   push_cast;rfl
#print axioms actual_rank2_Newton_packet_pair
#print axioms actual_rank2_weight_moments
#print axioms actual_rank2_weight_nonneg
end AdS5CFT4.Protected.TwoLoopBPS
