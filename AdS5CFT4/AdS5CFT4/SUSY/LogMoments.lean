import AdS5CFT4.Localization.BoxRadial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Logarithmic moments of the true ladder parameters
The substitution t=exp(−x) sends the open positive ray bijectively onto
(0,1). The Gamma integral then gives all log powers with their factorials,
including absolute integrability at the corner. -/
open Filter Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.Ladder
open Localization.BoxRadial

def mom (n k:ℕ) (t:ℝ) := t^n*(-log t)^k
private theorem exp_chart : (fun x:ℝ ↦ exp (-x)) '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩;exact ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩
  · intro ht;exact ⟨-log t,neg_pos.mpr (log_neg ht.1 ht.2),by simp [exp_log ht.1]⟩

theorem mom_value (n k:ℕ) : ∫ t,mom n k t ∂μ = (k.factorial:ℝ)/((n:ℝ)+1)^(k+1) := by
  have A : 0<(n:ℝ)+1 := by positivity
  have e (x:ℝ) : HasDerivAt (fun y:ℝ ↦ exp (-y)) (-exp (-x)) x := by
    simpa using ((hasDerivAt_id' x).neg.exp)
  rw [μ,←exp_chart,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ (e x).hasDerivWithinAt) (Real.exp_injective.comp neg_injective).injOn]
  have I : (∫ x in Ioi (0:ℝ),|-exp (-x)| • mom n k (exp (-x))) =
    ∫ x in Ioi (0:ℝ), x^(((k:ℝ)+1)-1)*exp (-(((n:ℝ)+1)*x)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change |-exp (-x)| * mom n k (exp (-x)) = _
    simp only [mom,log_exp,neg_neg,abs_neg,abs_of_pos (exp_pos _),add_sub_cancel_right,rpow_natCast]
    rw [show -(((n:ℝ)+1)*x)=(-x)+(n:ℝ)*(-x) by ring,exp_add,exp_natCast_mul];ring
  rw [I,integral_rpow_mul_exp_neg_mul_Ioi (by positivity) A,Gamma_nat_eq_factorial,
    show (k:ℝ)+1=((k+1:ℕ):ℝ) by push_cast;rfl,rpow_natCast]
  simp [one_div, div_eq_mul_inv, mul_comm]

theorem mom_int (n k:ℕ) : Integrable (mom n k) μ := by
  by_contra B
  have H:=mom_value n k
  rw [integral_undef B] at H
  have HP:0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact (ne_of_lt (by positivity : 0<(k.factorial:ℝ)/((n:ℝ)+1)^(k+1))) H

theorem mom_nn {t:ℝ} (ht:t∈Ioo (0:ℝ) 1) (n k:ℕ) : 0≤mom n k t := by
  have T:=ht.1
  have L:=neg_nonneg.mpr (log_neg ht.1 ht.2).le
  unfold mom;positivity

#print axioms mom_value
end AdS5CFT4.SUSY.Ladder
