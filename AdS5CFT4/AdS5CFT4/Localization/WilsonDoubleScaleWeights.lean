import AdS5CFT4.Localization.Planar
import Mathlib.Data.Nat.Factorial.BigOperators
/-! The exact actual finite-rank Laguerre source at a varying
coupling, expressed as the planar Bessel coefficient times an
explicit falling factorial ratio. The critical scale is not an
exchange of fixed-coupling genus and strong-coupling limits. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.WilsonDoubleScale
def w(a:ℝ)(k:ℕ):ℝ:=a^(2*k)/((k.factorial:ℝ)*(k+1).factorial)
def Z(a:ℝ):ℝ:=besselRatio (a^2)
def correction(n k:ℕ):ℝ:=∏j∈range (k+1),(1-(j:ℝ)/n)
theorem w_nonneg(a:ℝ)(k:ℕ):0≤w a k:=by unfold w;rw [pow_mul];positivity
theorem w_summable(a:ℝ):Summable (w a):=by
  apply (Real.summable_pow_div_factorial (a^2)).of_nonneg_of_le (w_nonneg a)
  intro k;unfold w
  rw [pow_mul]
  have H:1≤((k+1).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (k+1)
  rw [←div_div];exact div_le_self (by positivity) H
theorem z_eq(a:ℝ):Z a=∑'k,w a k:=by
  unfold Z besselRatio w
  simp_rw [pow_mul]
theorem z_pos(a:ℝ):0<Z a:=by
  rw [z_eq]
  exact (show 0<w a 0 by norm_num [w]).trans_le
    ((w_summable a).le_tsum 0 (fun j _↦w_nonneg a j))
theorem correction_cast {n k:ℕ}(N:0<n):
    correction n k=(n.descFactorial (k+1):ℝ)/(n:ℝ)^(k+1):=by
  by_cases K:k<n
  · unfold correction
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod,div_eq_mul_inv]
    have P: (n:ℝ)≠0:=by positivity
    rw [←inv_pow,←show (∏_j∈range (k+1),(n:ℝ)⁻¹)=(n:ℝ)⁻¹^(k+1) by simp,←prod_mul_distrib]
    apply prod_congr rfl;intro j J
    have JN:j≤n:=by have:=mem_range.mp J;omega
    rw [Nat.cast_sub JN]
    field_simp
  · have E:n≤k:=by omega
    unfold correction
    rw [Finset.prod_eq_zero (mem_range.mpr (show n<k+1 by omega)) (by
      have P:(n:ℝ)≠0:=by positivity
      simp [P]),Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,zero_div]
theorem rank_factor {n:ℕ}(N:0<n)(a:ℝ)(k:ℕ):
    planarRankTerm n k (a^2)=w a k*correction n k:=by
  rw [correction_cast N,Nat.descFactorial_eq_factorial_mul_choose]
  unfold planarRankTerm w
  rw [pow_mul]
  simp only [one_div,inv_pow,Nat.cast_mul]
  have P:(n:ℝ)≠0:=by positivity
  field_simp
  <;> ring
theorem finite_original {n:ℕ}(N:0<n)(a:ℝ):
    wilson n (sqrt (a^2/n))=exp (a^2/(2*n))*∑'k,w a k*correction n k:=by
  rw [wilson_scaled_tsum _ _ (sq_nonneg a)]
  simp_rw [rank_factor N]
  rw [show a^2/(n:ℝ)/2=a^2/(2*(n:ℝ)) by ring]
theorem corr_nonneg {n:ℕ}(N:0<n)(k:ℕ):0≤correction n k:=by rw [correction_cast N];positivity
theorem corr_zero {n k:ℕ}(N:0<n)(K:n≤k):correction n k=0:=by
  rw [correction_cast N,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,zero_div]
theorem corr_pos {n k:ℕ}(N:0<n)(K:k<n):0<correction n k:=by
  unfold correction
  apply prod_pos;intro j J
  have JN:j<n:=by have:=mem_range.mp J;omega
  have P:0<(n:ℝ):=by positivity
  exact sub_pos.mpr ((div_lt_one P).mpr (by exact_mod_cast JN))
#print axioms finite_original
end AdS5CFT4.Localization.WilsonDoubleScale
