import AdS5CFT4.Perturbative.BESDHMComplexSubtractions
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Absolutely integrable safe-strip bound for the actual complex
subtracted Gamma heat kernel and its complex derivative.
The condition is on Im(a), uniformly for bounded |a|. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MeasureTheory Set Filter

def stripWeight(b t:ℝ):ℝ:=t^2*Real.exp (b*t)/(Real.exp t-1)

theorem stripWeight_nonneg(b:ℝ){t:ℝ}(T:0<t):0≤stripWeight b t:=by
  unfold stripWeight
  exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (sub_nonneg.mpr (one_le_exp_iff.mpr T.le))

theorem stripWeight_bound(b:ℝ){t:ℝ}(T:0<t):
    stripWeight b t≤(t+t^2)*Real.exp ((b-1)*t):=by
  have E:0<Real.exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  have H:t/(Real.exp t-1)≤(1+t)/Real.exp t:=by
    apply (div_le_div_iff₀ E (Real.exp_pos t)).mpr
    linarith [Real.add_one_le_exp t]
  unfold stripWeight
  calc
    _=t*Real.exp (b*t)*(t/(Real.exp t-1)):=by ring
    _≤t*Real.exp (b*t)*((1+t)/Real.exp t):=
      mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by rw [show (b-1)*t=b*t-t by ring,Real.exp_sub];ring

theorem strip_decay_L1(b:ℝ)(B:b<1)(n:ℕ):
    Integrable (fun t:ℝ=>t^n*Real.exp ((b-1)*t)) timeMeasure:=by
  have E:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(n:ℝ)) (p:=1) (b:=1-b)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n] : -1<(n:ℝ)) (by norm_num) (by linarith)
  change Integrable _ timeMeasure at E
  apply E.congr
  filter_upwards with t
  rw [Real.rpow_natCast,Real.rpow_one]
  congr 2
  ring

theorem stripWeight_L1(b:ℝ)(B:b<1):Integrable (stripWeight b) timeMeasure:=by
  have E:(fun t:ℝ=>(t+t^2)*Real.exp ((b-1)*t))=
      fun t=>t^1*Real.exp ((b-1)*t)+t^2*Real.exp ((b-1)*t):=by funext t;ring
  have H:Integrable (fun t:ℝ=>(t+t^2)*Real.exp ((b-1)*t)) timeMeasure:=by
    rw [E]
    exact (strip_decay_L1 b B 1).add (strip_decay_L1 b B 2)
  apply H.mono'
  · exact (show Measurable (stripWeight b) by unfold stripWeight;fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_eq_abs,abs_of_nonneg (stripWeight_nonneg _ T)]
    exact stripWeight_bound _ T

def complexPhaseDensity(a:ℂ)(t:ℝ):ℂ:=
    (a*(t:ℂ)-Complex.sin (a*(t:ℂ)))/((t*(Real.exp t-1):ℝ):ℂ)
def complexDerivDensity(a:ℂ)(t:ℝ):ℂ:=
    (1-Complex.cos (a*(t:ℂ)))/((Real.exp t-1:ℝ):ℂ)

theorem complex_heat_der_bound(a:ℂ)(b:ℝ)(B:|a.im|≤b){t:ℝ}(T:0<t):
    ‖complexDerivDensity a t‖≤2*‖a‖^2*stripWeight b t:=by
  have E:0<Real.exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  have H:=complex_cos_sub_bound (a*(t:ℂ))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos T,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_pos T] at H
  unfold complexDerivDensity stripWeight
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos E]
  calc
    _≤(2*(‖a‖*t)^2*Real.exp (|a.im| * t))/(Real.exp t-1):=
      div_le_div_of_nonneg_right H E.le
    _≤(2*(‖a‖*t)^2*Real.exp (b*t))/(Real.exp t-1):=by gcongr
    _=_:=by ring

theorem complex_heat_value_bound(a:ℂ)(b:ℝ)(B:|a.im|≤b){t:ℝ}(T:0<t):
    ‖complexPhaseDensity a t‖≤2*‖a‖^3*stripWeight b t:=by
  have E:0<Real.exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  have H:=complex_sin_sub_bound (a*(t:ℂ))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos T,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul,abs_of_pos T] at H
  unfold complexPhaseDensity stripWeight
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos T E)]
  calc
    _≤(2*(‖a‖*t)^3*Real.exp (|a.im| * t))/(t*(Real.exp t-1)):=
      div_le_div_of_nonneg_right H (mul_nonneg T.le E.le)
    _≤(2*(‖a‖*t)^3*Real.exp (b*t))/(t*(Real.exp t-1)):=by gcongr
    _=_:=by field_simp [T.ne',E.ne'] <;>ring

theorem complex_heat_value_L1(a:ℂ)(A:|a.im|<1):Integrable (complexPhaseDensity a) timeMeasure:=by
  apply ((stripWeight_L1 |a.im| A).const_mul (2*‖a‖^3)).mono'
  · exact (show Measurable (complexPhaseDensity a) by unfold complexPhaseDensity;fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact complex_heat_value_bound a _ le_rfl T

theorem complex_heat_der_L1(a:ℂ)(A:|a.im|<1):Integrable (complexDerivDensity a) timeMeasure:=by
  apply ((stripWeight_L1 |a.im| A).const_mul (2*‖a‖^2)).mono'
  · exact (show Measurable (complexDerivDensity a) by unfold complexDerivDensity;fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact complex_heat_der_bound a _ le_rfl T

#print axioms stripWeight_L1
#print axioms complex_heat_value_L1
#print axioms complex_heat_der_L1
end AdS5CFT4.Perturbative.BES
