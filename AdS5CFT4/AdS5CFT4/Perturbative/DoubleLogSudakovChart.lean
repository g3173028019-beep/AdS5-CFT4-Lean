import AdS5CFT4.Perturbative.DoubleLogLadderDiagonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Actual two one-variable Sudakov logarithmic Jacobians and
domain inequalities in the leading ladder source. These justify
the log-coordinate ordered bounds used in the recursive integral.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleLog
open Real Set
open scoped Interval

theorem alpha_log_pull {A B:ℝ} (H:A≤B) {f:ℝ→ℝ} (F:Continuous f) :
    (∫ t in exp (-B)..exp (-A), f (-log t)/t)=∫ x in A..B,f x:=by
  have L:exp (-B)≤exp (-A):=exp_le_exp.mpr (by linarith)
  have P (t:ℝ) (T:t∈uIcc (exp (-B)) (exp (-A))):0<t:=by
    rw [uIcc_of_le L] at T
    exact (exp_pos _).trans_le T.1
  have D(t:ℝ)(T:t∈uIcc (exp (-B)) (exp (-A))):
      HasDerivAt (fun t:ℝ=> -log t) (-(1/t)) t:=by
    convert (Real.hasDerivAt_log (P t T).ne').neg using 1 <;>ring
  have C:ContinuousOn (fun t:ℝ=> -(1/t)) (uIcc (exp (-B)) (exp (-A))) :=
    (continuousOn_const.div continuousOn_id (fun t T=>(P t T).ne')).neg
  have E:=intervalIntegral.integral_comp_mul_deriv D C F
  simp only [Function.comp_apply,log_exp,neg_neg] at E
  rw [intervalIntegral.integral_symm A B] at E
  have I : (∫ t in exp (-B)..exp (-A),f (-log t)* -(1/t))=
    -(∫ t in exp (-B)..exp (-A),f (-log t)/t):=by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [I] at E
  linarith

theorem beta_log_pull {A B L:ℝ} (H:A≤B) {f:ℝ→ℝ} (F:Continuous f) :
    (∫ t in exp (A-L)..exp (B-L),f (L+log t)/t)=∫ z in A..B,f z:=by
  have Q:exp (A-L)≤exp (B-L):=exp_le_exp.mpr (by linarith)
  have P (t:ℝ) (T:t∈uIcc (exp (A-L)) (exp (B-L))):0<t:=by
    rw [uIcc_of_le Q] at T
    exact (exp_pos _).trans_le T.1
  have D(t:ℝ)(T:t∈uIcc (exp (A-L)) (exp (B-L))):
      HasDerivAt (fun t:ℝ=>L+log t) (1/t) t:=by
    convert (Real.hasDerivAt_log (P t T).ne').const_add L using 1 <;>ring
  have C:ContinuousOn (fun t:ℝ=>1/t) (uIcc (exp (A-L)) (exp (B-L))) :=
    continuousOn_const.div continuousOn_id (fun t T=>(P t T).ne')
  have E:=intervalIntegral.integral_comp_mul_deriv D C F
  simp only [Function.comp_apply,log_exp,show L+(A-L)=A by ring,show L+(B-L)=B by ring] at E
  rw [←E]
  apply intervalIntegral.integral_congr
  intro t ht
  ring

/-- Literal positive source longitudinal cut sαβ>1 and log variables. -/
theorem cut_chart {s α β : ℝ} (S:0<s) (A:0<α) (B:0<β) :
    1<s*α*β ↔ -log α<log s+log β := by
  have H:0<s*α*β:=by positivity
  rw [←Real.log_lt_log_iff (by norm_num:0<(1:ℝ)) H,Real.log_one,Real.log_mul (mul_pos S A).ne' B.ne',
    Real.log_mul S.ne' A.ne']
  constructor <;> intro E <;> linarith

#print axioms alpha_log_pull
#print axioms beta_log_pull
#print axioms cut_chart
end AdS5CFT4.Perturbative.DoubleLog
