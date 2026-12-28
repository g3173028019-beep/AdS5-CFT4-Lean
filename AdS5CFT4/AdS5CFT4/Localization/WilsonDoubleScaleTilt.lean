import AdS5CFT4.Localization.WilsonDoubleScaleWeights
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Exact moving saddle tilt. The tilted correction is bounded
between 0 and 1 for **every** occupation, including k≥N.
The cubic remainder is uniform on k≤N/2. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.WilsonDoubleScale
def tilted(n:ℕ)(a:ℝ):ℝ:=a*exp (-a/(2*n))
def resid(n:ℕ)(a:ℝ)(k:ℕ):ℝ:=exp ((a*k-a^2/2)/n)*correction n k
def quadratic(n k:ℕ):ℝ:=(k:ℝ)*(k+1)/(2*n)
def cubic(n k:ℕ):ℝ:=(k:ℝ)*(k+1)*(2*k+1)/(12*(n:ℝ)^2)
theorem log_le_second {x:ℝ}(X:0≤x)(H:x<1):log (1-x)≤ -x-x^2/2:=by
  have A:=Real.hasSum_pow_div_log_of_abs_lt_one (show |x|<1 by rwa [abs_of_nonneg X])
  have B:=A.summable.sum_le_tsum (range 2) (fun k _↦by positivity)
  rw [A.tsum_eq] at B
  norm_num [sum_range_succ] at B
  linarith
theorem log_rem {x:ℝ}(X:0≤x)(H:x≤1/2):
    |log (1-x)+x+x^2/2|≤2*x^3:=by
  have A:=Real.abs_log_sub_add_sum_range_le (show |x|<1 by rw [abs_of_nonneg X];linarith) 2
  rw [abs_of_nonneg X] at A
  norm_num [sum_range_succ] at A
  have B: x^3/(1-x)≤2*x^3:=by
    apply (div_le_iff₀ (show 0<1-x by linarith)).mpr
    nlinarith only [mul_nonneg (pow_nonneg X 3) (show 0≤1-2*x by linarith)]
  convert A.trans B using 2
  ring
theorem lin_sum (k:ℕ):∑j∈range (k+1),(j:ℝ)=(k:ℝ)*(k+1)/2:=by
  induction k with
  |zero=>simp
  |succ k IH=>rw [sum_range_succ,IH];push_cast;ring
theorem sq_sum (k:ℕ):∑j∈range (k+1),(j:ℝ)^2=(k:ℝ)*(k+1)*(2*k+1)/6:=by
  induction k with
  |zero=>simp
  |succ k IH=>rw [sum_range_succ,IH];push_cast;ring
theorem sum_quad (n k:ℕ):
    ∑j∈range (k+1),(j:ℝ)/n=quadratic n k:=by
  rw [←sum_div,lin_sum];unfold quadratic;ring
theorem sum_cubic (n k:ℕ):
    ∑j∈range (k+1),((j:ℝ)/n)^2/2=cubic n k:=by
  simp_rw [div_pow,←sum_div,sq_sum]
  unfold cubic;ring
theorem log_correction {n k:ℕ}(N:0<n)(K:k<n):
    log (correction n k)=∑j∈range (k+1),log (1-(j:ℝ)/n):=by
  unfold correction
  rw [log_prod]
  intro j J
  have P:0<(n:ℝ):=by positivity
  have JK:j<n:=by have:=mem_range.mp J;omega
  exact (sub_pos.mpr ((div_lt_one P).mpr (by exact_mod_cast JK))).ne'
theorem log_upper {n k:ℕ}(N:0<n)(K:k<n):
    log (correction n k)≤ -quadratic n k-cubic n k:=by
  rw [log_correction N K,←sum_quad,←sum_cubic,←sum_neg_distrib,←sum_sub_distrib]
  apply sum_le_sum;intro j J
  have JK:j<n:=by have:=mem_range.mp J;omega
  have P:0<(n:ℝ):=by positivity
  exact log_le_second (by positivity) ((div_lt_one P).mpr (by exact_mod_cast JK))
theorem log_error {n k:ℕ}(N:0<n)(K:k<n)(H:(k:ℝ)/n≤1/2):
    |log (correction n k)+quadratic n k+cubic n k|≤
      2*(k+1:ℝ)*((k:ℝ)/n)^3:=by
  rw [log_correction N K,←sum_quad,←sum_cubic,←sum_add_distrib,←sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑j∈range (k+1),2*((j:ℝ)/n)^3:=by
      apply sum_le_sum;intro j J
      have JK:j≤k:=Nat.le_of_lt_succ (mem_range.mp J)
      exact log_rem (by positivity) ((div_le_div_of_nonneg_right (by exact_mod_cast JK) (by positivity)).trans H)
    _≤∑_j∈range (k+1),2*((k:ℝ)/n)^3:=by
      apply sum_le_sum;intro j J
      gcongr
      exact Nat.le_of_lt_succ (mem_range.mp J)
    _=_:=by simp;ring
theorem resid_nonneg {n:ℕ}(N:0<n)(a:ℝ)(k:ℕ):0≤resid n a k:=by
  unfold resid;positivity [corr_nonneg N k]
theorem exponent_identity (n k:ℕ)(a:ℝ):
    (a*k-a^2/2)/n-quadratic n k=
       -((k:ℝ)-a)^2/(2*n)-(k:ℝ)/(2*n):=by unfold quadratic;ring
theorem resid_bound {n:ℕ}(N:0<n)(a:ℝ)(k:ℕ):resid n a k≤1:=by
  by_cases K:k<n
  · have C:=corr_pos N K
    rw [resid,←exp_log C,←exp_add,exp_le_one_iff]
    have H:=log_upper N K
    have G:0≤cubic n k:=by unfold cubic;positivity
    have E:=exponent_identity n k a
    have F: -((k:ℝ)-a)^2/(2*n)-(k:ℝ)/(2*n)≤0:=by
      have P:0≤((k:ℝ)-a)^2/(2*n):=by positivity
      have Q:0≤(k:ℝ)/(2*n):=by positivity
      rw [neg_div];linarith
    linarith
  · simp [resid,corr_zero N (by omega : n≤k)]
theorem w_tilt (n:ℕ)(a:ℝ)(k:ℕ):
    w (tilted n a) k*resid n a k=exp (-a^2/(2*n))*(w a k*correction n k):=by
  unfold w tilted resid
  rw [mul_pow,←exp_natCast_mul]
  push_cast
  have E:2*(k:ℝ)*(-a/(2*(n:ℝ)))+(a*(k:ℝ)-a^2/2)/n=-a^2/(2*n):=by ring
  rw [show a^(2*k)*exp (2*↑k*(-a/(2*↑n)))/(↑k.factorial*↑(k+1).factorial)*
      (exp ((a*↑k-a^2/2)/↑n)*correction n k)=
      exp (2*↑k*(-a/(2*↑n)))*exp ((a*↑k-a^2/2)/↑n)*(a^(2*k)/(↑k.factorial*↑(k+1).factorial)*correction n k) by ring,
      ←exp_add,E]
theorem actual_tilt {n:ℕ}(N:0<n)(a:ℝ):
    wilson n (sqrt (a^2/n))=exp (a^2/n)*∑'k,w (tilted n a) k*resid n a k:=by
  have simp_value: (∑'k,w (tilted n a) k*resid n a k)=(exp (-a^2/(2*n)))*(∑'k,w a k*correction n k):=by
    simp_rw [w_tilt];rw [tsum_mul_left]
  rw [finite_original N,simp_value,←mul_assoc,←exp_add]
  have E:a^2/(n:ℝ)+ -a^2/(2*n)=a^2/(2*n):=by ring
  rw [E]
#print axioms log_error
#print axioms resid_bound
#print axioms actual_tilt
end AdS5CFT4.Localization.WilsonDoubleScale
