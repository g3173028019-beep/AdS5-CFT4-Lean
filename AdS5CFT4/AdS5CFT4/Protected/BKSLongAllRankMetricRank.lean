import AdS5CFT4.Protected.BKSLongAllRankMetric
import AdS5CFT4.Protected.BKSLongAllRankWitness
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_right)
open scoped Classical BigOperators
variable {N:ℕ}
def ncScaledMetric(n:ℂ):Mat 3 ℂ:=!![2*n^2*(3*n^2+13),-50*n^3,-2*n*(6*n^2+1);-50*n^3,n^2*(35*n^2+60),10*n^2*(n^2+1);-2*n*(6*n^2+1),10*n^2*(n^2+1),3*n^4+2]
lemma ncScaledMetric_det(n:ℂ):(ncScaledMetric n).det=10*n^4*(n^2-9)*(n^2-4)^2*(3*n^2-2):=by
 norm_num [ncScaledMetric,Matrix.det_fin_three] <;>ring
theorem actual_ncGram_scaled(hN:0<N):(2*(N:ℂ)^2*(3*(N:ℂ)^2+13))•ncGramMatrix N=ncGramMatrix N 0 0•ncScaledMetric (N:ℂ):=by
 obtain ⟨X,Y,Z⟩:=actual_ncGram_sym hN
 have E:=actual_ncGram_scaled_entries hN
 dsimp only at E
 obtain ⟨B,C,D,L,F⟩:=E
 apply Matrix.ext;intro i j
 fin_cases i <;>fin_cases j
 · change (2*(N:ℂ)^2*(3*(N:ℂ)^2+13))*ncGramMatrix N 0 0=ncGramMatrix N 0 0*(2*(N:ℂ)^2*(3*(N:ℂ)^2+13))
   ring
 · change (2*(N:ℂ)^2*(3*(N:ℂ)^2+13))*ncGramMatrix N 0 1=ncGramMatrix N 0 0*(-50*(N:ℂ)^3)
   linear_combination (2*(N:ℂ)^2)*B
 · change (2*(N:ℂ)^2*(3*(N:ℂ)^2+13))*ncGramMatrix N 0 2=ncGramMatrix N 0 0*(-2*(N:ℂ)*(6*(N:ℂ)^2+1))
   linear_combination (2*(N:ℂ))*C
 · change (2*(N:ℂ)^2*(3*(N:ℂ)^2+13))*ncGramMatrix N 1 0=ncGramMatrix N 0 0*(-50*(N:ℂ)^3)
   rw [X];linear_combination (2*(N:ℂ)^2)*B
 · change (2*(N:ℂ)^2*(3*(N:ℂ)^2+13))*ncGramMatrix N 1 1=ncGramMatrix N 0 0*((N:ℂ)^2*(35*(N:ℂ)^2+60))
   linear_combination (N:ℂ)^2*D
 · change (2*(N:ℂ)^2*(3*(N:ℂ)^2+13))*ncGramMatrix N 1 2=ncGramMatrix N 0 0*(10*(N:ℂ)^2*((N:ℂ)^2+1))
   linear_combination (2*(N:ℂ)^2)*L
 · change (2*(N:ℂ)^2*(3*(N:ℂ)^2+13))*ncGramMatrix N 2 0=ncGramMatrix N 0 0*(-2*(N:ℂ)*(6*(N:ℂ)^2+1))
   rw [Z];linear_combination (2*(N:ℂ))*C
 · change (2*(N:ℂ)^2*(3*(N:ℂ)^2+13))*ncGramMatrix N 2 1=ncGramMatrix N 0 0*(10*(N:ℂ)^2*((N:ℂ)^2+1))
   rw [Y];linear_combination (2*(N:ℂ)^2)*L
 · change (2*(N:ℂ)^2*(3*(N:ℂ)^2+13))*ncGramMatrix N 2 2=ncGramMatrix N 0 0*(3*(N:ℂ)^4+2)
   linear_combination F
theorem actual_ncGram_det_nonzero(hN:4≤N):(ncGramMatrix N).det≠0:=by
 have a:ncGramMatrix N 0 0≠0:=by
   intro H;apply actual_ncU_nonzero (N:=N) (by omega)
   apply (Gaussian.inner_self_zero_iff _).mp
   exact H
 have hn:(4:ℝ)≤N:=by exact_mod_cast hN
 have hN9:0<(N:ℝ)^2-9:=by nlinarith
 have hN4:0<(N:ℝ)^2-4:=by nlinarith
 have hN2:0<3*(N:ℝ)^2-2:=by nlinarith
 have T:0<(10:ℝ)*(N:ℝ)^4*((N:ℝ)^2-9)*((N:ℝ)^2-4)^2*(3*(N:ℝ)^2-2):=by positivity
 have Q:(ncScaledMetric (N:ℂ)).det≠0:=by rw [ncScaledMetric_det];exact_mod_cast T.ne'
 have H:=congrArg Matrix.det (actual_ncGram_scaled (N:=N) (by omega))
 rw [Matrix.det_smul,Matrix.det_smul,Fintype.card_fin] at H
 intro Z;rw [Z,mul_zero] at H
 exact (mul_ne_zero (pow_ne_zero 3 a) Q) H.symm
def ncAllRankState(N:ℕ)(v:Fin 3→ℂ):Poly 2 N:=∑i:Fin 3,C (v i)*ncLongBasis N i
lemma ncStateGramRead(v:Fin 3→ℂ)(i:Fin 3):Gaussian.inner (ncLongBasis N i) (ncAllRankState N v)=(ncGramMatrix N*ᵥv) i:=by
 unfold ncAllRankState
 rw [inner_sum_right]
 simp only [inner_const_mul_actual_right,Matrix.mulVec,dotProduct,ncGramMatrix]
 apply sum_congr rfl;intro j _;ring
theorem actual_ncAllRankState_nonzero(hN:4≤N)(v:Fin 3→ℂ)(hv:v≠0):ncAllRankState N v≠0:=by
 intro H
 have T:ncGramMatrix N*ᵥv=0:=by
   funext i;rw [←ncStateGramRead,H];unfold Gaussian.inner;simp only [map_zero,mul_zero,MeasureTheory.integral_zero,Pi.zero_apply]
 apply hv
 exact Matrix.mulVec_injective_of_det_ne_zero (actual_ncGram_det_nonzero hN) (by simpa only [Matrix.mulVec_zero] using T)
theorem actual_ncAllRankState_positive(hN:4≤N)(v:Fin 3→ℂ)(hv:v≠0):0<(Gaussian.inner (ncAllRankState N v) (ncAllRankState N v)).re:=Gaussian.self_pos _ (actual_ncAllRankState_nonzero hN v hv)
#print axioms ncScaledMetric_det
#print axioms actual_ncGram_scaled
#print axioms actual_ncGram_det_nonzero
#print axioms actual_ncAllRankState_positive
end AdS5CFT4.Protected.TwoLoopBPS
