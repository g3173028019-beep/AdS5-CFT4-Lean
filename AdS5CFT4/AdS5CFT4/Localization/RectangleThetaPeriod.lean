import AdS5CFT4.Localization.RectangleThetaUniform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! # True arbitrary-charge periodic horizontal row
This is the literal sum of the original signed B₂ cells, not an
assumed Poisson expansion. Its periodization is L1 by genuine
unfolding of the real line. The positive row Fourier coefficient
is the previously computed full-line heat transform.
-/
noncomputable section
open Real Filter MeasureTheory Set Function Finset
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open DGWLattice IIBR4Lattice

def periodize(p y t:ℝ):ℝ:=∑'d:ℤ,w p y (t+d)
def line(y:ℝ)(c:ℤ)(x:ℝ):ℝ:=periodize c y ((c:ℝ)*x)
theorem w_measurable(p y:ℝ):Measurable (w p y):=by
  unfold w;exact mc.comp (by unfold hcost;fun_prop)
theorem period_measurable(p y:ℝ):Measurable (periodize p y):=by
  unfold periodize;exact Measurable.tsum (fun d↦(w_measurable p y).comp (by fun_prop))

theorem period(p y:ℝ):Periodic (periodize p y) 1:=by
  intro t;unfold periodize
  have H: (∑'d:ℤ,w p y (t+((d+1:ℤ):ℝ)))=∑'d:ℤ,w p y (t+d):=
    (Equiv.addRight (1:ℤ)).tsum_eq (fun d:ℤ↦w p y (t+d))
  rw [←H];apply tsum_congr;intro d;congr 1;push_cast;ring

theorem line_period(y:ℝ)(c:ℤ):Periodic (line y c) 1:=by
  intro x;unfold line;rw [mul_add,mul_one]
  simpa using (period c y).int_mul c ((c:ℝ)*x)
theorem line_short(y:ℝ){c:ℤ}(C:c≠0):Periodic (line y c) (1/(c:ℝ)):=by
  have H:(c:ℝ)≠0:=by exact_mod_cast C
  intro x;unfold line;rw [mul_add,mul_one_div_cancel H,period]

theorem w_int(p y:ℝ)(P:0 < p)(Y:0 < y):Integrable (w p y):=by
  have A:=mul_pos P Y
  have W:=((integrable_weight A).const_mul (48*y^2/(π^2*(p*y))))
  apply W.mono' (w_measurable p y).aestronglyMeasurable
  filter_upwards with x
  unfold w cell
  rw [if_neg (hpos p y x P Y).ne']
  rw [Real.norm_eq_abs]
  exact (abs_integral_le_integral_abs).trans (by simpa only [Real.norm_eq_abs,mix] using row_gauss_bound p y x P Y)

theorem period_int(p y:ℝ)(P:0 < p)(Y:0 < y):Integrable (periodize p y) unit:=by
  have I(d:ℤ):Integrable (fun x:ℝ↦w p y (x+d)) unit:=((w_int p y P Y).comp_add_right (d:ℝ)).integrableOn
  have S:= (w_int p y P Y).norm.hasSum_intervalIntegral_comp_add_int.summable
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at S
  let f:=fun d:ℤ↦fun x:ℝ↦w p y (x+d)
  have J:Integrable (Function.uncurry f) (Measure.count.prod unit):=by
    apply (integrable_prod_iff (stronglyMeasurable_uncurry_of_countable (fun d:ℤ↦
      ((w_measurable p y).comp (by fun_prop:Measurable (fun x:ℝ↦x+(d:ℝ)))).stronglyMeasurable)).aestronglyMeasurable).2
    refine ⟨Eventually.of_forall I,integrable_count_iff.2 ?_⟩
    exact S.norm
  apply J.integral_prod_right.congr
  filter_upwards [J.prod_left_ae] with x H
  rw [integral_countable H]
  simp [f,Function.uncurry,periodize,Measure.real]

theorem period_unfold(p y:ℝ)(q:ℤ)(P:0 < p)(Y:0 < y):
    (∫x:ℝ,osc q x*periodize p y x ∂unit)=∫x:ℝ,osc q x*w p y x:=by
  let f:=fun x:ℝ↦osc q x*w p y x
  have I:Integrable f:=(w_int p y P Y).bdd_mul (c:=1) (f:=osc q)
    (by unfold osc;fun_prop) (Eventually.of_forall (fun t↦by rw [Real.norm_eq_abs];exact abs_cos_le_one _))
  have T (d:ℤ):Integrable (fun t:ℝ↦f (t+d)) unit:=(I.comp_add_right (d:ℝ)).integrableOn
  have V:=I.norm.hasSum_intervalIntegral_comp_add_int.summable
  have K:=I.hasSum_intervalIntegral_comp_add_int
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at V K
  have L(x:ℝ):osc q x*periodize p y x=∑'d:ℤ,f (x+d):=by
    have E(d:ℤ):f (x+d)=osc q x*w p y (x+d):=by
      unfold f osc
      rw [show 2*π*(q:ℝ)*(x+d)=2*π*(q:ℝ)*x+((q*d:ℤ):ℝ)*(2*π) by push_cast;ring,Real.cos_add_int_mul_two_pi]
    simp_rw [E,tsum_mul_left]
    rfl
  simp_rw [L]
  rw [←integral_tsum_of_summable_integral_norm T V,K.tsum_eq]
theorem positive_line_transform(y:ℝ)(Y:0 < y)(p q:ℤ)(P:0 < p):
    (∫x:ℝ,osc (p*q:ℤ) x*line y p x ∂unit)=sqrt y*schwinger p q (π*y):=by
  have P0:0 < (p:ℝ):=by exact_mod_cast P
  let f:=fun t:ℝ↦osc q t*periodize p y t
  have gper:Periodic f 1:=by
    intro t;unfold f osc;rw [show 2*π*(q:ℝ)*(t+1)=2*π*(q:ℝ)*t+(q:ℝ)*(2*π) by ring,Real.cos_add_int_mul_two_pi,period]
  have I:Integrable f unit:=(period_int p y P0 Y).bdd_mul (c:=1) (f:=osc q)
    (by unfold osc;fun_prop) (Eventually.of_forall (fun t↦by rw [Real.norm_eq_abs];exact abs_cos_le_one _))
  have J:IntervalIntegrable f volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num: (0:ℝ)≤1)).2 I
  have K:=gper.intervalIntegral_add_zsmul_eq p 0 (gper.intervalIntegrable₀ one_ne_zero J)
  simp only [zero_add,zsmul_eq_mul,mul_one,smul_eq_mul] at K
  rw [←intervalIntegral.integral_of_le zero_le_one]
  have E(x:ℝ):osc (p*q:ℤ) x*line y p x=f ((p:ℝ)*x):=by unfold line f osc;push_cast;ring_nf
  simp_rw [E]
  rw [intervalIntegral.integral_comp_mul_left _ P0.ne',mul_zero,mul_one,smul_eq_mul,K]
  rw [inv_mul_cancel_left₀ P0.ne',intervalIntegral.integral_of_le zero_le_one]
  unfold f
  rw [period_unfold p y q P0 Y,actual_unfolded_fourier p q y P0 Y]
#print axioms period_int
#print axioms period_unfold
#print axioms positive_line_transform
end AdS5CFT4.Localization.RectangleBorel
