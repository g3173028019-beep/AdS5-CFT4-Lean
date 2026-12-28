import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # The first genuine log-radius convolution of the four-spoke graph

For one positive hyperspherical mode k the radial edge is exp(−k|x−y|).
Its two-edge convolution is evaluated on the entire real axis by the three
actual domains x<0, 0<x<y, x>y, not by dimensional analysis. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real Set MeasureTheory
open scoped Interval
set_option linter.unusedSimpArgs false

def green (k x:ℝ) :=exp (-k*|x|)
def path2 (k y x:ℝ) :=green k x*green k (y-x)
theorem green_integrable {k:ℝ} (K:0<k) : Integrable (green k):=by
  have A:IntegrableOn (green k) (Iic 0):=(integrableOn_exp_mul_Iic K 0).congr_fun (fun x h=>by unfold green;rw [abs_of_nonpos h];ring_nf) measurableSet_Iic
  have B:IntegrableOn (green k) (Ioi 0):=(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr K) 0).congr_fun (fun x h=>by unfold green;rw [abs_of_pos h]) measurableSet_Ioi
  simpa only [Iic_union_Ioi,integrableOn_univ] using A.union B

theorem path2_int {k:ℝ} (K:0<k) (y:ℝ) : Integrable (path2 k y):=by
  apply (green_integrable K).mono' (by unfold path2 green;fun_prop)
  apply Filter.Eventually.of_forall;intro x
  have H : green k (y-x)≤1:=by unfold green;apply exp_le_one_iff.mpr;exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
  change ‖green k x*green k (y-x)‖≤green k x
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold green;positivity)]
  simpa using mul_le_mul_of_nonneg_left H (show 0≤green k x by unfold green;positivity)

theorem read2_pos {k y:ℝ} (K:0<k) (Y:0≤y) : (∫x:ℝ,path2 k y x)=exp (-k*y)*(y+1/k):=by
  have A:EqOn (path2 k y) (fun x=>exp (-k*y)*exp ((2*k)*x)) (Iic 0):=by
    intro x X;change x≤0 at X;unfold path2 green;dsimp;rw [abs_of_nonpos X,abs_of_nonneg (by linarith:y-x≥0),←exp_add,←exp_add];congr 1;ring
  have B:EqOn (path2 k y) (fun _=>exp (-k*y)) (Icc 0 y):=by
    intro x X;unfold path2 green;dsimp;rw [abs_of_nonneg X.1,abs_of_nonneg (sub_nonneg.mpr X.2),←exp_add];congr 1;ring
  have C:EqOn (path2 k y) (fun x=>exp (k*y)*exp ((-(2*k))*x)) (Ioi y):=by
    intro x X;change y<x at X;unfold path2 green;dsimp;rw [abs_of_nonneg (by linarith:0≤x),abs_of_nonpos (by linarith:y-x≤0),←exp_add,←exp_add];congr 1;ring
  have T:0<2*k:=by positivity
  have I:=path2_int K y
  rw [←intervalIntegral.integral_Iic_add_Ioi (b:=0) I.integrableOn I.integrableOn,
      ←intervalIntegral.integral_interval_add_Ioi (a:=0) (b:=y) I.integrableOn I.integrableOn,
      setIntegral_congr_fun measurableSet_Iic A,intervalIntegral.integral_congr (by simpa [uIcc_of_le Y] using B),
      setIntegral_congr_fun measurableSet_Ioi C,integral_const_mul,integral_const_mul,
      integral_exp_mul_Iic T,integral_exp_mul_Ioi (neg_lt_zero.mpr T),intervalIntegral.integral_const]
  simp only [mul_zero,exp_zero,sub_zero,smul_eq_mul]
  have J:exp (k*y)*exp (-(2*k)*y)=exp (-k*y):=by rw [←exp_add];congr 1;ring
  field_simp [K.ne'];ring_nf at J ⊢;linarith

theorem radial_two {k:ℝ} (K:0<k) (y:ℝ) : (∫x:ℝ,path2 k y x)=green k y*(|y|+1/k):=by
  rcases le_or_gt 0 y with H|H
  · simpa [green,abs_of_nonneg H] using read2_pos K H
  · have h:=read2_pos K (neg_nonneg.mpr H.le)
    rw [←integral_neg_eq_self (path2 k (-y)) volume] at h
    have E:(fun x=>path2 k (-y) (-x))=path2 k y:=by
      funext x;unfold path2 green;rw [show -y- -x= -(y-x) by ring,abs_neg,abs_neg]
    rw [E] at h;simpa [green,abs_of_neg H] using h

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.radial_two
