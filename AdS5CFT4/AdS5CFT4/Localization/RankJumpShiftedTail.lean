import AdS5CFT4.Localization.RankJumpShiftedPositive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! True exponential tails of both flux parities after the
removable pole is regularized. At fixed integer flux all ordinary
polynomial moments remain integrable even when Gaussian damping
is completely removed. -/
noncomputable section
open Real Set MeasureTheory Finset
namespace AdS5CFT4.Localization.RankJumpShifted
open BoundaryFlavor

def tailBase(odd:Bool)(a:ℝ):ℝ:=if odd then regularOdd a else 1/(2*cosh (π*a))
def tailPoly(odd:Bool)(m:ℕ)(a:ℝ):ℝ:=if odd then oddPoly m a else evenPoly m a
def tailC(m:ℕ):ℝ:=(exp π+2)*(1+((m:ℝ)+1)^2)^m

theorem odd_regular_even(a:ℝ):regularOdd (-a)=regularOdd a:=by
  rw [odd_regular_factor,odd_regular_factor,mul_neg,sinhc_even]

theorem even_base_bound(a:ℝ):1/(2*cosh (π*a))≤exp (-π*|a|):=by
  have H:cosh (π*a)=cosh (π*|a|):=by
    by_cases A:0≤a
    · rw [abs_of_nonneg A]
    · rw [abs_of_neg (lt_of_not_ge A),mul_neg,cosh_neg]
  rw [H,show -π*|a|= -(π*|a|) by ring,exp_neg,←one_div]
  apply div_le_div_of_nonneg_left zero_le_one (exp_pos _) ?_
  rw [cosh_eq]
  linarith [exp_pos (-(π*|a|))]

theorem odd_base_bound(a:ℝ):regularOdd a≤(exp π+2)*(1+|a|)*exp (-π*|a|):=by
  have E:regularOdd a=regularOdd |a|:=by
    by_cases A:0≤a
    · rw [abs_of_nonneg A]
    · rw [abs_of_neg (lt_of_not_ge A),odd_regular_even]
  rw [E]
  let u:=|a|
  have U:0≤u:=abs_nonneg a
  change regularOdd u≤(exp π+2)*(1+u)*exp (-π*u)
  by_cases H:u≤1
  · calc
      _≤1:=odd_regular_bound _
      _≤exp (π-π*u):=by rw [←exp_zero];apply exp_le_exp.mpr;nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr H)]
      _=exp π*exp (-π*u):=by rw [sub_eq_add_neg,exp_add];ring
      _≤_:=by
        have Q:exp π≤(exp π+2)*(1+u):=by nlinarith [mul_nonneg (exp_pos π).le U]
        exact mul_le_mul_of_nonneg_right Q (exp_pos _).le
  · have U1:1<u:=lt_of_not_ge H
    have A:0<u:=zero_lt_one.trans U1
    have B:2≤exp (2*π*u):=by
      have Q:=add_one_le_exp (2*π*u)
      nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr U1.le),pi_gt_three]
    have C:exp (-(2*π*u))≤1/2:=by
      rw [exp_neg,inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) B
    have D:exp (-(π*u))≤exp (π*u)/2:=by
      calc
        _=exp (π*u)*exp (-(2*π*u)):=by rw [←exp_add];congr 1;ring
        _≤_:=by exact (mul_le_mul_of_nonneg_left C (exp_pos _).le).trans_eq (by ring)
    have S:exp (π*u)/2≤2*sinh (π*u):=by rw [sinh_eq];linarith
    rw [regularOdd,if_neg A.ne']
    calc
      _≤u/(exp (π*u)/2):=div_le_div_of_nonneg_left U (by positivity) S
      _=2*u*exp (-π*u):=by rw [show -π*u= -(π*u) by ring,exp_neg];ring
      _≤_:=by
        have Q:2*u≤(exp π+2)*(1+u):=by nlinarith [mul_nonneg (exp_pos π).le U]
        exact mul_le_mul_of_nonneg_right Q (exp_pos _).le

theorem polynomial_tail_bound(m:ℕ)(odd:Bool)(a:ℝ):
    tailPoly odd m a≤(1+((m:ℝ)+1)^2)^m*(1+|a|)^(2*m):=by
  have F(j:ℕ)(J:j∈range m)(δ:ℝ)(D:0≤δ)(D1:δ≤1):
      a^2+((j:ℝ)+δ)^2≤(1+((m:ℝ)+1)^2)*(1+|a|)^2:=by
    have E:((j:ℝ)+δ)≤(m:ℝ)+1:=by
      have T:(j:ℝ) ≤ m :=by exact_mod_cast (mem_range.mp J).le
      linarith
    have Q:=pow_le_pow_left₀ (by positivity : 0≤(j:ℝ)+δ) E 2
    have A:a^2≤(1+|a|)^2:=by nlinarith [abs_nonneg a,sq_abs a]
    have U:1≤(1+|a|)^2:=by nlinarith [abs_nonneg a,sq_nonneg (|a|)]
    have V:=mul_le_mul_of_nonneg_left U (sq_nonneg ((m:ℝ)+1))
    nlinarith
  cases odd
  · unfold tailPoly evenPoly
    simp only [Bool.false_eq_true,if_false]
    calc
      _≤∏j∈range m,(1+((m:ℝ)+1)^2)*(1+|a|)^2:=
        prod_le_prod₀ (fun j _=>by positivity) (fun j J=>F j J (1/2) (by norm_num) (by norm_num))
      _=_:=by simp [prod_const,mul_pow,pow_mul]
  · unfold tailPoly oddPoly
    simp only [if_true]
    calc
      _≤∏j∈range m,(1+((m:ℝ)+1)^2)*(1+|a|)^2:=
        prod_le_prod₀ (fun j _=>by positivity) (fun j J=>F j J 1 zero_le_one le_rfl)
      _=_:=by simp [prod_const,mul_pow,pow_mul]

theorem weight_exp_tail(odd:Bool)(m:ℕ)(a:ℝ):
    (if odd then oddWeight m a else evenWeight m a)≤tailC m*(1+|a|)^(2*m+1)*exp (-π*|a|):=by
  have P:0≤tailPoly odd m a:=by cases odd <;>simp [tailPoly,(even_poly_pos m a).le,(odd_poly_pos m a).le]
  have E:(if odd then oddWeight m a else evenWeight m a)=tailPoly odd m a*tailBase odd a:=by
    cases odd <;>simp [tailPoly,tailBase,oddWeight,evenWeight,div_eq_mul_inv,one_div]
  have B:0≤tailBase odd a:=by
    cases odd
    · simp only [tailBase,Bool.false_eq_true,if_false];positivity
    · exact (odd_regular_pos a).le
  have T:tailBase odd a≤(exp π+2)*(1+|a|)*exp (-π*|a|):=by
    cases odd
    · simp only [tailBase,Bool.false_eq_true,if_false]
      apply (even_base_bound a).trans
      apply le_mul_of_one_le_left (exp_pos _).le
      nlinarith [exp_pos π,abs_nonneg a,mul_nonneg (exp_pos π).le (abs_nonneg a)]
    · simpa [tailBase] using odd_base_bound a
  rw [E]
  have H:=mul_le_mul (polynomial_tail_bound m odd a) T B
    (by positivity : 0≤(1+((m:ℝ)+1)^2)^m*(1+|a|)^(2*m))
  exact H.trans_eq (by unfold tailC;rw [pow_succ];ring)

#print axioms weight_exp_tail
end AdS5CFT4.Localization.RankJumpShifted
