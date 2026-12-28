import AdS5CFT4.SUSY.ComplexSpinGaussCoeff
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Uniform complex-weight zero-balanced Gauss logarithmic coefficient
bound on every bounded Re h>0 packet. The actual weighted recurrence
has ratio 1+O(n^-2) uniformly in |h|≤M. No shifted real-coefficient
majorant with a stronger endpoint power singularity is used. -/
noncomputable section
namespace AdS5CFT4.SUSY.ComplexSpin
open Real Complex Filter

def coefficientMajor(M:ℝ):ℝ:=3*M^2+2*M+1

lemma actual_complex_norm_nat(n:ℕ):‖(n:ℂ)‖=(n:ℝ):=by
  rw [←Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

lemma actual_complex_norm_nat_plus(n:ℕ):‖(n:ℂ)+1‖=(n:ℝ)+1:=by
  rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem actual_complex_ratio_exponential(h:ℂ)(H:0<h.re)(M:ℝ)(M1:1≤M)(B:‖h‖≤M)(n:ℕ)(N:0<n):
    ‖complexRatio h n‖≤Real.exp (coefficientMajor M/((n:ℝ)*(n+1))):=by
  have M0:0<M:=zero_lt_one.trans_le M1
  have X:0<(n:ℝ):=by exact_mod_cast N
  have A:‖h^2-1‖≤M^2+1:=(norm_sub_le _ _).trans (by
    rw [norm_pow,norm_one]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg h) B _) _)
  have C:‖h-1‖≤M+1:=(norm_sub_le _ _).trans (by rw [norm_one];exact add_le_add_left B _)
  have V:‖(h^2-1)*(n:ℂ)+2*h*(h-1)‖≤(M^2+1)*n+2*M*(M+1):=by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul,actual_complex_norm_nat,show ‖(2:ℂ)‖=2 by norm_num]
    exact add_le_add (mul_le_mul_of_nonneg_right A X.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left B (by norm_num)) C (norm_nonneg _) (by positivity))
  have Y:(n:ℝ)≤‖2*h+(n:ℂ)‖:=by
    have E:=Complex.re_le_norm (2*h+(n:ℂ))
    simp [Complex.mul_re] at E
    linarith
  have D:((n:ℝ)+1)^2*(n:ℝ)≤‖((n:ℂ)+1)^2*(2*h+n)‖:=by
    rw [norm_mul,norm_pow,actual_complex_norm_nat_plus]
    exact mul_le_mul_of_nonneg_left Y (sq_nonneg _)
  have K:0<((n:ℝ)+1)^2*(n:ℝ):=by positivity
  have L:(M^2+1)*n+2*M*(M+1)≤coefficientMajor M*((n:ℝ)+1):=by
    unfold coefficientMajor
    nlinarith [mul_nonneg (sq_nonneg M) X.le,mul_nonneg M0.le X.le]
  have E:‖complexRatio h n-1‖≤coefficientMajor M/((n:ℝ)*(n+1)):=by
    rw [actual_complex_ratio_diff h H, norm_div]
    calc
      _≤((M^2+1)*n+2*M*(M+1))/‖((n:ℂ)+1)^2*(2*h+n)‖:=
        div_le_div_of_nonneg_right V (norm_nonneg _)
      _≤((M^2+1)*n+2*M*(M+1))/(((n:ℝ)+1)^2*n):=
        div_le_div_of_nonneg_left (by positivity) K D
      _≤coefficientMajor M*((n:ℝ)+1)/(((n:ℝ)+1)^2*n):=
        div_le_div_of_nonneg_right L K.le
      _=_:=by field_simp [X.ne',show (n:ℝ)+1≠0 by positivity]
  have F:‖complexRatio h n‖≤‖complexRatio h n-1‖+1:=by
    have J:=norm_add_le (complexRatio h n-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at J
    exact J
  exact (F.trans (add_le_add_left E 1)).trans (Real.add_one_le_exp _)

theorem actual_complex_weighted_bound(h:ℂ)(H:0<h.re)(M:ℝ)(M1:1≤M)(B:‖h‖≤M)(n:ℕ):
    ‖complexWeighted h (n+1)‖≤M*Real.exp (coefficientMajor M*(1-1/((n:ℝ)+1))):=by
  induction n with
  | zero=>
    rw [actual_complex_weighted_one h H]
    simpa using B
  | succ n ih=>
    rw [actual_complex_weighted_step h H,norm_mul]
    have P:=actual_complex_ratio_exponential h H M M1 B (n+1) (Nat.succ_pos _)
    calc
      _≤Real.exp (coefficientMajor M/(((n+1:ℕ):ℝ)*((n+1:ℕ)+1)))*‖complexWeighted h (n+1)‖:=
        mul_le_mul_of_nonneg_right P (norm_nonneg _)
      _≤Real.exp (coefficientMajor M/(((n+1:ℕ):ℝ)*((n+1:ℕ)+1)))*
          (M*Real.exp (coefficientMajor M*(1-1/((n:ℝ)+1)))):=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _=_:=by
        push_cast
        rw [←mul_assoc,mul_comm (Real.exp _) M,mul_assoc,←Real.exp_add]
        congr 2
        field_simp [show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+1+1≠0 by positivity]
        ring

def complexLogBound(M:ℝ):ℝ:=1+M*Real.exp (coefficientMajor M)
lemma actual_complexLogBound_pos(M:ℝ)(M1:1≤M):0<complexLogBound M:=by
  unfold complexLogBound
  positivity [le_trans (by norm_num :0≤(1:ℝ)) M1]

theorem actual_complex_coeff_bound(h:ℂ)(H:0<h.re)(M:ℝ)(M1:1≤M)(B:‖h‖≤M)(n:ℕ):
    ‖complexCoeff h n‖≤complexLogBound M/((n:ℝ)+1):=by
  apply (le_div_iff₀ (by positivity :0<(n:ℝ)+1)).mpr
  rw [mul_comm,←actual_complex_norm_nat_plus,←norm_mul]
  change ‖complexWeighted h n‖≤complexLogBound M
  cases n with
  | zero=>
    unfold complexWeighted complexLogBound
    rw [actual_complex_coeff_zero]
    norm_num
    positivity
  | succ n=>
    apply (actual_complex_weighted_bound h H M M1 B n).trans
    have Q:0≤coefficientMajor M:=by unfold coefficientMajor;positivity [le_trans (by norm_num :0≤(1:ℝ)) M1]
    have E:Real.exp (coefficientMajor M*(1-1/((n:ℝ)+1)))≤Real.exp (coefficientMajor M):=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right Q (by
        have J:0≤1/((n:ℝ)+1):=by positivity
        linarith))
    unfold complexLogBound
    have L:=mul_le_mul_of_nonneg_left E (show 0≤M by linarith)
    linarith

#print axioms actual_complex_ratio_exponential
#print axioms actual_complex_coeff_bound
end AdS5CFT4.SUSY.ComplexSpin
