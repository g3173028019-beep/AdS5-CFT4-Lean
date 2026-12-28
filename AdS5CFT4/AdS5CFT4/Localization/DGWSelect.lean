import AdS5CFT4.Localization.DGWRows
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! # Project the original signed theta lattice over a genuine axion period
Individual rows c≠0 have a second period 1/c, so only c=±1 can contribute.
The exchange of the row sum and axion integral is absolutely controlled. -/
open Real MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWSelect
open DGWLattice DGWRows IIBR4Lattice
open IIBR4Projector (char₁ cchar ch_norm ch_re char_int vanishes)
open IIBR4Fourier (osc twist)
abbrev unit := IIBR4Constant.unit
theorem cap_nn {y : ℝ} (hy : 0<y) : 0≤cap y := by unfold cap scale;positivity
theorem line_i {y : ℝ} (hy : 0<y) (c : ℤ) : Integrable (line y c) unit := by
  by_cases hc : c=0
  · subst c;rw [show line y 0=fun _ ↦periodize y 0 0 by funext x;simp [line]];exact integrable_const _
  · apply ((IIBR4Projector.line_i hy c).const_mul (cap y)).mono' (mline _ _).aestronglyMeasurable
    exact Eventually.of_forall (fun x ↦by rw [Real.norm_eq_abs];exact row_major hy hc x)

theorem kill {y : ℝ} (hy : 0<y) {c : ℤ} (h1 : c≠1) (hn : c≠ -1) :
    (∫x,osc x*line y c x ∂unit)=0 := by
  have H : (∫ x in (0:ℝ)..1,char₁ x*(line y c x:ℂ))=0 := by
    by_cases hc : c=0
    · subst c;apply vanishes (one y 0) (δ:=1/2)
      · intro x;simp [line]
      · intro n;obtain ⟨m,e⟩ := (char_int _).1 n
        have j : (2:ℤ)*m=1 := by exact_mod_cast (show (2:ℝ)*m=1 by linarith)
        omega
    · apply vanishes (one y c) (short y hc)
      intro n;obtain ⟨m,e⟩ := (char_int _).1 n
      have nz : (c:ℝ)≠0 := by exact_mod_cast hc
      have j : c*m=1 := by exact_mod_cast (show (c:ℝ)*m=1 by rw [e,mul_one_div_cancel nz])
      exact (Int.eq_one_or_neg_one_of_mul_eq_one j).elim h1 hn
  have I := line_i hy c
  have J : Integrable (fun x ↦char₁ x*(line y c x:ℂ)) unit := by
    apply I.norm.mono' (cchar.measurable.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable I.aestronglyMeasurable))
    exact Eventually.of_forall (fun x ↦by change ‖char₁ x*(line y c x:ℂ)‖≤_;rw [norm_mul,ch_norm,one_mul,Complex.norm_real])
  rw [intervalIntegral.integral_of_le zero_le_one] at H
  have V := integral_re J;rw [H] at V
  simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,ch_re,Complex.zero_re,osc] using V

theorem mirror (y x : ℝ) : line y (-1) x=line y 1 x := by
  unfold line periodize;simp only [Int.cast_neg,Int.cast_one,neg_one_mul,one_mul];nth_rw 1 [←tsum_comp_neg]
  apply tsum_congr;intro d;unfold w;push_cast;rw [←neg_add,neg_sq,neg_sq]

def mode (y : ℝ) (hy : 0<y) := ∫ x in (0:ℝ)..1,osc x*theta (point x y hy)
theorem extract {y : ℝ} (hy : 0<y) : mode y hy=∫x,osc x*line y 1 x ∂unit := by
  let src (c : ℤ) (x : ℝ) := osc x*line y c x
  have I (c : ℤ) : Integrable (src c) unit := twist (line_i hy c) measurable_id
  let Z := ∫x,‖src 0 x‖ ∂unit
  have base := (IIBR4Fourier.twist_mean hy).mul_left (cap y)
  have S : Summable (fun c : ℤ ↦∫x,‖src c x‖ ∂unit) := by
    refine (((hasSum_ite_eq (0:ℤ) Z).summable).add base).of_nonneg_of_le (fun _ ↦integral_nonneg (fun _ ↦norm_nonneg _)) ?_
    intro c;by_cases hc : c=0
    · subst c;simp only [ite_true];apply le_add_of_nonneg_right;exact mul_nonneg (cap_nn hy) (integral_nonneg (IIBR4Projector.line_nn hy 0))
    · simp only [if_neg hc,zero_add];rw [←integral_const_mul]
      apply integral_mono (I c).norm ((IIBR4Projector.line_i hy c).const_mul (cap y));intro x
      change ‖osc x*line y c x‖≤_;rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (row_major hy hc x)
  have A (x : ℝ) : osc x*theta (point x y hy)=osc x/4+1/2*∑' c : ℤ,src c x := by
    rw [split x y hy];unfold src;rw [tsum_mul_left];ring
  have V (c : ℤ) (hc : c∉({1,-1}:Finset ℤ)) : ∫ x,src c x ∂unit=0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc;exact kill hy hc.1 hc.2
  have E0 : (∫x,osc x ∂unit)=0 := by
    rw [←intervalIntegral.integral_of_le zero_le_one];unfold osc
    rw [intervalIntegral.integral_comp_mul_left _ (by positivity : 2*π≠0)]
    simp [integral_cos]
  have Io : Integrable osc unit := ((show Continuous osc by unfold osc;fun_prop).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have joint : Integrable (Function.uncurry src) (Measure.count.prod unit) := by
    apply (integrable_prod_iff (stronglyMeasurable_uncurry_of_countable (fun c ↦by
      apply Measurable.stronglyMeasurable;unfold src osc;fun_prop)).aestronglyMeasurable).2
    refine ⟨Eventually.of_forall I,integrable_count_iff.2 ?_⟩
    exact S.norm
  have sum_i : Integrable (fun x ↦∑' c : ℤ,src c x) unit := by
    apply joint.integral_prod_right.congr;filter_upwards [joint.prod_left_ae] with x hx
    rw [integral_countable hx];simp [Function.uncurry,Measure.real]
  unfold mode;rw [intervalIntegral.integral_of_le zero_le_one];simp_rw [A]
  rw [integral_add (Io.div_const _) (sum_i.const_mul _),integral_div,integral_const_mul,
    E0,zero_div,zero_add,←integral_tsum_of_summable_integral_norm I S,tsum_eq_sum V]
  norm_num [src,mirror];ring

#print axioms extract
end AdS5CFT4.Localization.DGWSelect
