import AdS5CFT4.Localization.CurvatureAngleKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
/-! Taylor cancellations give a uniform summable mesh error. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureAngle

lemma sine_error {t:ℝ}(T:0<t):|sin (2*t)-2*t|≤(4/3)*t^3:=by
  have A:0<2*t:=by positivity
  apply abs_le.mpr
  constructor
  · nlinarith only [sin_gt_sub_cube A]
  · nlinarith only [(sin_lt A).le,show 0≤(4/3)*t^3 by positivity]
lemma cosine_error {t:ℝ}(T:0<t):|cos (2*t)-1|≤2*t^2:=by
  have A:0<2*t:=by positivity
  apply abs_le.mpr
  constructor
  · nlinarith only [one_sub_sq_div_two_lt_cos A.ne']
  · linarith only [cos_le_one (2*t),sq_nonneg t]
lemma cosine_error4 {t:ℝ}(T:0<t):|cos (2*t)-1+2*t^2|≤(2/3)*t^4:=by
  have A:0<2*t:=by positivity
  apply abs_le.mpr
  constructor
  · nlinarith only [one_sub_sq_div_two_lt_cos A.ne',show 0≤(2/3)*t^4 by positivity]
  · nlinarith only [cos_lt_one_sub_sq_div_two_add_pow_four A.ne']
lemma triangle3 (a b c:ℝ):|a-b+c|≤|a|+|b|+|c|:=
  (abs_add_le _ _).trans (add_le_add_left (abs_sub a b) (|c|))
lemma positive_weight {a b M:ℝ}(A:0≤a)(B:|b|≤M):|a*b|≤a*M:=by
  rw [abs_mul,abs_of_nonneg A]
  exact mul_le_mul_of_nonneg_left B A
lemma taylor_slope_bound {t:ℝ}(T:0<t):|slope t|≤12:=by
  have E:4*t*sin (2*t)-2*t^2*cos (2*t)-3*(1-cos (2*t))=
    (4*t)*(sin (2*t)-2*t)-(2*t^2)*(cos (2*t)-1)+3*(cos (2*t)-1+2*t^2):=by ring
  unfold slope
  rw [abs_div,abs_of_pos (pow_pos T _),div_le_iff₀ (pow_pos T _),E]
  refine (triangle3 _ _ _).trans ?_
  have P:=positive_weight (show 0≤4*t by positivity) (sine_error T)
  have Q:=positive_weight (show 0≤2*t^2 by positivity) (cosine_error T)
  have R:=positive_weight (show 0≤(3:ℝ) by norm_num) (cosine_error4 T)
  refine (add_le_add (add_le_add P Q) R).trans ?_
  nlinarith only [sq_nonneg (t^2)]

lemma raw_slope_bound {t:ℝ}(T:0<t):|slope t|≤(4*t+2*t^2+6)/t^4:=by
  have C:|cos (2*t)-1|≤2:=(abs_sub _ _).trans (by rw [abs_one];linarith only [abs_cos_le_one (2*t)])
  have E:4*t*sin (2*t)-2*t^2*cos (2*t)-3*(1-cos (2*t))=
    4*t*sin (2*t)-2*t^2*cos (2*t)+3*(cos (2*t)-1):=by ring
  unfold slope
  rw [abs_div,abs_of_pos (pow_pos T _),E]
  apply (div_le_div_iff_of_pos_right (pow_pos T _)).mpr
  refine (triangle3 _ _ _).trans ?_
  have P:=positive_weight (show 0≤4*t by positivity) (abs_sin_le_one (2*t))
  have Q:=positive_weight (show 0≤2*t^2 by positivity) (abs_cos_le_one (2*t))
  have R:=positive_weight (show 0≤(3:ℝ) by norm_num) C
  exact (add_le_add (add_le_add P Q) R).trans (by ring_nf; exact le_rfl)

theorem slope_bound {t:ℝ}(T:0<t):|slope t|≤320/(1+t)^2:=by
  by_cases A:t≤1
  · apply (taylor_slope_bound T).trans
    apply (le_div_iff₀ (by positivity : 0 < (1+t)^2)).2
    have H:(1+t)^2≤(2:ℝ)^2:=pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith only [H]
  · have H:1≤t:=le_of_not_ge A
    apply (raw_slope_bound T).trans
    apply (div_le_div_iff₀ (pow_pos T _) (by positivity : 0 < (1+t)^2)).2
    have P:t≤t^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr H) T.le]
    have K:4*t+2*t^2+6≤12*t^2:=by nlinarith only [P,H]
    have L:(1+t)^2≤4*t^2:=by
      calc
        _≤(2*t)^2:=pow_le_pow_left₀ (by positivity) (by linarith) _
        _=_:=by ring
    have M:=mul_le_mul K L (sq_nonneg _) (by positivity :0≤12*t^2)
    nlinarith only [M,sq_nonneg (t^2)]

#print axioms slope_bound
end AdS5CFT4.Localization.CurvatureAngle
