import AdS5CFT4.Protected.SO6SingletResolventLargeRank
/-! Literal normalization of the historically verified original
singlet Gram and D2 coefficients. The measured-source leaves
SO6SingletGramSpectrum/OriginalRead (actual Gaussian) and
SO6SingletCompleteRows (actual D2) are preserved byte-exact but
the post-reset closure is 163 leaves. These are their literal
real formulas, as physical input; the field-rank normalization
and resolvent readout are newly kernel checked. -/
noncomputable section
namespace AdS5CFT4.Protected.SingletResolve
open Matrix Finset
open scoped Matrix

def historicalGram(n:ℝ):Mat:=
 let d:=n^2-1
 !![d*(84*d^2-216*d+852)/n^2,d*(24*d^2-336*d+792)/n^2,d*(336*d-48)/n,d*(216*d-168)/n;
    d*(24*d^2-336*d+792)/n^2,d*(144*d^2-96*d+912)/n^2,d*(96*d-288)/n,d*(336*d-48)/n;
    d*(336*d-48)/n,d*(96*d-288)/n,96*d*(3*d+1),48*d*(d+7);
    d*(216*d-168)/n,d*(336*d-48)/n,48*d*(d+7),24*d*(7*d+9)]
def historicalRows(n:ℝ):Mat:=
 !![18*n,-4*n,14,-4;-4*n,8*n,4,-24;24,-24,24*n,0;20,-20,4*n,0]

theorem true_rank_gram_scale(n:ℝ)(hn:n≠0):
 (n^2*(n^2-1))•gram (1/n)=historicalGram n:=by
 ext i j;fin_cases i <;>fin_cases j <;>
   norm_num [historicalGram,gram,Matrix.smul_apply,smul_eq_mul] <;>
   field_simp [hn] <;>ring

theorem true_rank_generator(n:ℝ)(hn:n≠0):
 (2*n)•H (1/n)=(historicalRows n).transpose:=by
 ext i j;fin_cases i <;>fin_cases j <;>
   norm_num [historicalRows,H,Matrix.smul_apply,smul_eq_mul] <;>
   field_simp [hn] <;>ring

theorem true_rank_normalized_source(n:ℝ)(hn:2≤n)(v:Vec):
 dotProduct source (historicalGram n *ᵥ v)/dotProduct source (historicalGram n *ᵥ source)=
 metric (1/n) source v/metric (1/n) source source:=by
 rw [←true_rank_gram_scale n (by linarith),smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul]
 have A:n^2*(n^2-1)≠0:=by
   apply mul_ne_zero (pow_ne_zero _ (by linarith))
   nlinarith
 simp only [smul_eq_mul,metric]
 exact mul_div_mul_left _ _ A

#print axioms true_rank_gram_scale
#print axioms true_rank_generator
#print axioms true_rank_normalized_source
end AdS5CFT4.Protected.SingletResolve
