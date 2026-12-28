import AdS5CFT4.Localization.CurvatureNotebookAsymLaurent
/-! Actual all-g sinh generating identity (1510.02098 Eq.3.20):
the negative Laurent part S_+ and reflected positive part are
the two absolutely convergent exponential-series combinations.
This is independent of the physical QSC curvature formula. -/
noncomputable section
open Complex Real Set Filter
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.WilsonZeros

def a(g φ:ℝ):ℝ:=2*g*(π-φ)
def b(g φ:ℝ):ℝ:=2*g*(π+φ)
def Splus(g φ:ℝ)(z:ℂ):ℂ:=∑'n:ℕ,(sourceI (n+1) g φ:ℂ)*(z⁻¹)^(n+1)
def sinhGenerator(g φ:ℝ)(z:ℂ):ℂ:=
    Complex.sinh (2*π*(g:ℂ)*(z+z⁻¹))*Complex.exp (-2*(g:ℂ)*(φ:ℂ)*(z-z⁻¹))

lemma a_pos {g φ:ℝ}(G:0<g)(H:|φ|<π):0<a g φ:=by
  unfold a
  exact mul_pos (by positivity) (sub_pos.mpr (abs_lt.mp H).2)
lemma b_pos {g φ:ℝ}(G:0<g)(H:|φ|<π):0<b g φ:=by
  unfold b
  exact mul_pos (by positivity) (by linarith only [(abs_lt.mp H).1])
lemma ab_arg(g φ:ℝ):a g φ*b g φ=arg g φ:=by unfold a b arg D;ring
lemma ba_arg(g φ:ℝ):b g φ*a g φ=arg g φ:=by rw [mul_comm,ab_arg]
lemma I_source_mode(g φ:ℝ)(H:|φ|<π)(n:ℕ):
    (sourceI n g φ:ℂ)=(negativeMode (a g φ) (b g φ) n-
          (-1:ℂ)^n*positiveMode (a g φ) (b g φ) n)/2:=by
  rw [actual_tilted_Bessel _ _ _ H]
  unfold normalized factor positiveMode negativeMode
  rw [ab_arg]
  push_cast
  unfold a b
  push_cast
  simp only [mul_pow]
  ring
lemma symmetric_mode(g φ:ℝ)(n:ℕ):
    positiveMode (a g φ) (b g φ) n=negativeMode (b g φ) (a g φ) n:=by
  unfold positiveMode negativeMode
  rw [mul_comm (b g φ) (a g φ)]

lemma Splus_abs {g φ:ℝ}(G:0<g)(H:|φ|<π){z:ℂ}(Z:z≠0):
    Summable (fun n:ℕ=>‖(sourceI (n+1) g φ:ℂ)*(z⁻¹)^(n+1)‖):=by
  have A:=a_pos G H
  have B:=b_pos G H
  have S:=negative_asym_abs A B Z
  have T:=negative_asym_abs B A Z
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun n=> ?_) ((S.add T).div_const 2)
  rw [I_source_mode _ _ H, symmetric_mode,show ((negativeMode (a g φ) (b g φ) (n+1)-
      (-1:ℂ)^(n+1)*negativeMode (b g φ) (a g φ) (n+1))/2)*(z⁻¹)^(n+1)=
      (negativeMode (a g φ) (b g φ) (n+1)*(z⁻¹)^(n+1)-
        (-1:ℂ)^(n+1)*(negativeMode (b g φ) (a g φ) (n+1)*(z⁻¹)^(n+1)))/2 by ring,
    norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact le_rfl

lemma upper_reflect(g φ:ℝ)(H:|φ|<π)(n:ℕ)(z:ℂ)(Z:z≠0):
    (positiveMode (a g φ) (b g φ) n*z^n-
      positiveMode (b g φ) (a g φ) n*(-z)^n)/2=
      -(sourceI n g φ:ℂ)*(-z)^n:=by
  rw [I_source_mode _ _ H]
  unfold negativeMode positiveMode
  rw [ab_arg,ba_arg]
  push_cast
  rw [neg_pow]
  have S:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [←mul_pow];simp
  linear_combination (-(1/2:ℂ)*(a g φ:ℂ)^n*(shiftBessel n (arg g φ):ℂ)*z^n)*S

lemma lower_actual(g φ:ℝ)(H:|φ|<π)(n:ℕ)(z:ℂ)(Z:z≠0):
    (negativeMode (a g φ) (b g φ) n*(z⁻¹)^n-
      negativeMode (b g φ) (a g φ) n*((-z)⁻¹)^n)/2=
      (sourceI n g φ:ℂ)*(z⁻¹)^n:=by
  rw [I_source_mode _ _ H,symmetric_mode,inv_neg,neg_pow]
  ring

theorem actual_sinh_laurent(g φ:ℝ)(G:0<g)(H:|φ|<π)(z:ℂ)(Z:z≠0):
    sinhGenerator g φ z=Splus g φ z-Splus g φ (-z⁻¹):=by
  have A:=a_pos G H
  have B:=b_pos G H
  have P:=actual_asymmetric_laurent A B Z
  have Q:=actual_asymmetric_laurent B A (neg_ne_zero.mpr Z)
  have PA:Summable (fun n:ℕ=>positiveMode (a g φ) (b g φ) n*z^n):=(positive_asym_abs A B Z).of_norm
  have PB:Summable (fun n:ℕ=>positiveMode (b g φ) (a g φ) n*(-z)^n):=(positive_asym_abs B A (neg_ne_zero.mpr Z)).of_norm
  have NA:Summable (fun n:ℕ=>negativeMode (a g φ) (b g φ) (n+1)*(z⁻¹)^(n+1)):=(negative_asym_abs A B Z).of_norm
  have NB:Summable (fun n:ℕ=>negativeMode (b g φ) (a g φ) (n+1)*((-z)⁻¹)^(n+1)):=
    (negative_asym_abs B A (neg_ne_zero.mpr Z)).of_norm
  unfold sinhGenerator
  have Gen:Complex.sinh (2*π*(g:ℂ)*(z+z⁻¹))*Complex.exp (-2*(g:ℂ)*(φ:ℂ)*(z-z⁻¹))=
      (Complex.exp (2*π*(g:ℂ)*(z+z⁻¹)+(-2*(g:ℂ)*(φ:ℂ)*(z-z⁻¹)))-
       Complex.exp (-(2*π*(g:ℂ)*(z+z⁻¹))+(-2*(g:ℂ)*(φ:ℂ)*(z-z⁻¹))))/2:=by
    rw [Complex.sinh,Complex.exp_add,Complex.exp_add]
    ring
  rw [Gen]
  have E:2*π*(g:ℂ)*(z+z⁻¹)+(-2*(g:ℂ)*(φ:ℂ)*(z-z⁻¹))=
    (a g φ:ℂ)*z+(b g φ:ℂ)*z⁻¹:=by unfold a b;push_cast;ring
  have F:-(2*π*(g:ℂ)*(z+z⁻¹))+(-2*(g:ℂ)*(φ:ℂ)*(z-z⁻¹))=
    (b g φ:ℂ)*(-z)+(a g φ:ℂ)*(-z)⁻¹:=by unfold a b;push_cast;rw [inv_neg];ring
  rw [E,F,P,Q]
  have U:((∑'n:ℕ,positiveMode (a g φ) (b g φ) n*z^n)-
      (∑'n:ℕ,positiveMode (b g φ) (a g φ) n*(-z)^n))/2=
      -Splus g φ (-z⁻¹):=by
    rw [←PA.tsum_sub PB,←tsum_div_const]
    simp_rw [upper_reflect g φ H _ z Z]
    have T:Summable (fun n:ℕ=>-(sourceI n g φ:ℂ)*(-z)^n):=by
      apply ((PA.sub PB).div_const 2).congr
      intro n
      exact upper_reflect g φ H n z Z
    rw [T.tsum_eq_zero_add]
    have K:sourceI 0 g φ=0:=by rw [actual_tilted_Bessel _ _ _ H];norm_num [normalized,factor]
    rw [K]
    simp only [Complex.ofReal_zero,neg_zero,zero_mul,zero_add]
    unfold Splus
    rw [←tsum_neg]
    apply tsum_congr
    intro n
    rw [inv_neg,inv_inv]
    ring
  have L:((∑'n:ℕ,negativeMode (a g φ) (b g φ) (n+1)*(z⁻¹)^(n+1))-
      (∑'n:ℕ,negativeMode (b g φ) (a g φ) (n+1)*((-z)⁻¹)^(n+1)))/2=
      Splus g φ z:=by
    rw [←NA.tsum_sub NB,←tsum_div_const]
    unfold Splus
    apply tsum_congr
    intro n
    exact lower_actual g φ H _ z Z
  linear_combination U+L

#print axioms Splus_abs
#print axioms actual_sinh_laurent
end AdS5CFT4.Localization.CurvatureNotebookBessel
