import AdS5CFT4.Protected.BKSLongAllRankMetricRank
import AdS5CFT4.Protected.BKSLongAllRankProjection
import AdS5CFT4.Protected.BKSLongAllRankSourceMeasure
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport (inner_add_left inner_add_right inner_sub_right inner_conj)
open scoped Classical BigOperators ComplexConjugate
variable {N:ℕ}
lemma ncMetric_den_nonzero(hN:2≤N):3*(N:ℂ)^2+13≠0:=by
 exact_mod_cast (show 3*(N:ℝ)^2+13≠0 from (show 0<3*(N:ℝ)^2+13 by positivity).ne')
lemma ncMetric_plus_nonzero(hN:2≤N):(N:ℂ)^2+1≠0:=by
 exact_mod_cast (show (N:ℝ)^2+1≠0 from (show 0<(N:ℝ)^2+1 by positivity).ne')
theorem actual_ncGram_abs11(hN:2≤N):ncGramMatrix N 0 0=8*(N:ℂ)^2*((N:ℂ)^2-1)*(3*(N:ℂ)^2+13):=by
 have H:=actual_ncAllProtected_orth hN 0
 change Gaussian.inner (ncA N*ncK N) (ncAllProtected N)=0 at H
 rw [ncAllProtected,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,ncAllProject,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_const_mul_actual_right,inner_const_mul_actual_right,actual_ncAllSourcePair (by omega)] at H
 change -32*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2+1)-(ncAllPcoef N*ncGramMatrix N 0 0+ncAllScoef N*ncGramMatrix N 0 2)=0 at H
 unfold ncAllPcoef ncAllScoef at H
 have E: (3*(N:ℂ)^2-2)*(-32*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2+1))+4*(N:ℂ)*ncGramMatrix N 0 0+8*ncGramMatrix N 0 2=0:=by
   set d:ℂ:=3*(N:ℂ)^2-2
   have hd:d≠0:=ncDen_nonzero hN
   field_simp [hd] at H
   dsimp [d] at H ⊢
   linear_combination H
 have M:=actual_ncGram_scaled_entries (N:=N) (by omega)
 dsimp only at M
 have T:((N:ℂ)^2+1)*(3*(N:ℂ)^2-2)*(ncGramMatrix N 0 0-8*(N:ℂ)^2*((N:ℂ)^2-1)*(3*(N:ℂ)^2+13))=0:=by
   linear_combination ((N:ℂ)*(3*(N:ℂ)^2+13)/4)*E-2*M.2.1
 exact sub_eq_zero.mp ((mul_eq_zero.mp T).resolve_left (mul_ne_zero (ncMetric_plus_nonzero hN) (ncDen_nonzero hN)))
theorem actual_ncGram_absolute(hN:2≤N):ncGramMatrix N=(4*((N:ℂ)^2-1))•ncScaledMetric (N:ℂ):=by
 have hn:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have S0:2*(N:ℂ)^2*(3*(N:ℂ)^2+13)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)) (ncMetric_den_nonzero hN)
 have H:=actual_ncGram_scaled (N:=N) (by omega)
 rw [actual_ncGram_abs11 hN] at H
 apply Matrix.ext;intro i j
 have T:=congrArg (fun M:Mat 3 ℂ=>M i j) H
 simp only [Matrix.smul_apply,smul_eq_mul] at T ⊢
 apply mul_left_cancel₀ S0
 linear_combination T
theorem actual_ncAllProjectNorm(hN:2≤N):Gaussian.inner (ncAllProject N) (ncAllProject N)=128*((N:ℂ)^2-1)*((N:ℂ)^2-2)*((N:ℂ)^2+1)/(3*(N:ℂ)^2-2):=by
 rw [ncAllProject,AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,inner_const_mul_actual_left,inner_const_mul_actual_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right]
 simp only [inner_const_mul_actual_right,ncAllPcoef_real,ncAllScoef_real]
 change ncAllPcoef N*(ncAllPcoef N*ncGramMatrix N 0 0+ncAllScoef N*ncGramMatrix N 0 2)+ncAllScoef N*(ncAllPcoef N*ncGramMatrix N 2 0+ncAllScoef N*ncGramMatrix N 2 2)=_
 rw [actual_ncGram_absolute hN]
 norm_num [ncScaledMetric,Matrix.smul_apply,smul_eq_mul]
 unfold ncAllPcoef ncAllScoef
 set d:ℂ:=3*(N:ℂ)^2-2
 have hd:d≠0:=ncDen_nonzero hN
 field_simp [hd]
 dsimp [d]
 ring
lemma ncWeight_den_nonzero(hN:2≤N):(N:ℂ)^2-1≠0:=by
 have T:(2:ℝ)≤N:=by exact_mod_cast hN
 exact_mod_cast (show (N:ℝ)^2-1≠0 by nlinarith)
theorem actual_ncAllLongWeight(hN:2≤N):Gaussian.inner (ncAllProject N) (ncAllProject N)/Gaussian.inner (ncSource N) (ncSource N)=8*((N:ℂ)^2-2)/(((N:ℂ)^2-1)*(3*(N:ℂ)^2-2)):=by
 rw [actual_ncAllProjectNorm hN,actual_ncAllSourceNorm (by omega)]
 field_simp [ncDen_nonzero hN,ncWeight_den_nonzero hN,ncMetric_plus_nonzero hN] <;>ring
#print axioms actual_ncGram_absolute
#print axioms actual_ncAllProjectNorm
#print axioms actual_ncAllLongWeight
end AdS5CFT4.Protected.TwoLoopBPS
