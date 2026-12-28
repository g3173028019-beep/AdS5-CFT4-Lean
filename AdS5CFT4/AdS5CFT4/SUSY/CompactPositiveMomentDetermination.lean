import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Algebra.Exponential
/-! Exact compact moment determinacy for finite positive measures, via
the actual characteristic exponential expansion. Only bounded support
and finite mass are used. This will be applied twice to the measured
collinear inversion data, with no moment truncation assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Complex Real Set Filter MeasureTheory
open scoped Topology Classical

def charCell(t:ℝ)(n:ℕ)(x:ℝ):ℂ:=((t:ℂ)*(x:ℂ)*Complex.I)^n/(n.factorial:ℂ)
def charBound(t:ℝ)(n:ℕ):ℝ:=|t|^n/(n.factorial:ℝ)

lemma actual_charCell_bound(t:ℝ)(n:ℕ)(x:ℝ)(X:x∈Icc (0:ℝ) 1):
    ‖charCell t n x‖≤charBound t n:=by
  unfold charCell charBound
  rw [norm_div,norm_pow,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg X.1,
    show ‖(n.factorial:ℂ)‖=(n.factorial:ℝ) by rw [←Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) X.1) (mul_le_of_le_one_right (abs_nonneg _) X.2) _) (by positivity)

lemma actual_charBound_summable(t:ℝ):Summable (charBound t):=
  (NormedSpace.expSeries_div_hasSum_exp |t|).summable

theorem actual_compact_measure_char_series(μ:Measure ℝ)[IsFiniteMeasure μ]
    (S:∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1)(t:ℝ):
    HasSum (fun n:ℕ=>∫x,charCell t n x ∂μ) (charFun μ t):=by
  have I(n:ℕ):Integrable (charCell t n) μ:=by
    have M:Measurable (charCell t n):=by unfold charCell;fun_prop
    exact (integrable_const (charBound t n)).mono' M.aestronglyMeasurable
      (S.mono (fun x hx=>actual_charCell_bound t n x hx))
  have B(n:ℕ):(∫x,‖charCell t n x‖ ∂μ)≤charBound t n*μ.real univ:=by
    rw [mul_comm,←smul_eq_mul,←integral_const]
    exact integral_mono_ae (I n).norm (integrable_const _) (S.mono fun x hx=>actual_charCell_bound t n x hx)
  have J:Summable (fun n=>∫x,‖charCell t n x‖ ∂μ):=
    ((actual_charBound_summable t).mul_right (μ.real univ)).of_nonneg_of_le
      (fun n=>integral_nonneg (fun x=>norm_nonneg _)) B
  have E:=hasSum_integral_of_summable_integral_norm I J
  rw [charFun_apply_real]
  convert E using 1
  apply integral_congr_ae
  filter_upwards with x
  exact ((NormedSpace.expSeries_div_hasSum_exp ((t:ℂ)*(x:ℂ)*Complex.I)).tsum_eq.trans (congrFun Complex.exp_eq_exp_ℂ _).symm).symm

lemma actual_charCell_read(μ:Measure ℝ)(t:ℝ)(n:ℕ):
    (∫x,charCell t n x ∂μ)=((t:ℂ)*Complex.I)^n/(n.factorial:ℂ)*((∫x,x^n ∂μ:ℝ):ℂ):=by
  have E:(fun x=>charCell t n x)=fun x:ℝ=>(((t:ℂ)*Complex.I)^n/(n.factorial:ℂ))*((x^n:ℝ):ℂ):=by
    funext x
    unfold charCell
    push_cast
    rw [mul_pow,mul_pow,mul_pow]
    ring
  rw [E,integral_const_mul]
  congr 1
  exact integral_ofReal (𝕜:=ℂ)

theorem actual_compact_measure_determined(μ ν:Measure ℝ)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (S:∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1)(T:∀ᵐ x ∂ν,x∈Icc (0:ℝ) 1)
    (H:∀n:ℕ,(∫x,x^n ∂μ)=(∫x,x^n ∂ν)):μ=ν:=by
  apply Measure.ext_of_charFun
  funext t
  have A:=actual_compact_measure_char_series μ S t
  have B:=actual_compact_measure_char_series ν T t
  simp_rw [actual_charCell_read,H] at A
  simp_rw [actual_charCell_read] at B
  exact A.unique B

#print axioms actual_compact_measure_determined
end AdS5CFT4.SUSY.CollinearCauchy
