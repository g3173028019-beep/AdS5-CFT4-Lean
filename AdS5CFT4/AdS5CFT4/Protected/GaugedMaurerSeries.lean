import AdS5CFT4.Protected.GaugedScalarPotential
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! # Actual directional exponential derivative and the noncommuting Maurer–Cartan current
A uniform factorial majorant justifies differentiating the genuine matrix
exponential. In particular we do not replace d(exp X) by (exp X)dX for
two generally noncommuting matrices. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar
open BigOperators Matrix NormedSpace Set
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
def insert (X Y:M) (n:ℕ):M:=((n+1).factorial:ℂ)⁻¹ •
  (∑ i ∈ Finset.range (n+1),X^(n-i)*Y*X^i)
def dexp (X Y:M):M:=deriv (fun h:ℂ=>exp (X+h • Y)) 0
lemma insert_bound (X Y:M) (n:ℕ) {R:ℝ} (hr:‖X‖≤R):
    ‖insert X Y n‖≤‖Y‖*(R^n/n.factorial):=by
  have R0:0≤R:=(norm_nonneg _).trans hr
  have each (i:ℕ) (hi:i∈Finset.range (n+1)):‖X^(n-i)*Y*X^i‖≤‖Y‖*R^n:=by
    have I:(n-i)+i=n:=by have:=Finset.mem_range.mp hi;omega
    calc ‖X^(n-i)*Y*X^i‖≤(‖X‖^(n-i)*‖Y‖)*‖X‖^i:=by
           exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _))) (norm_pow_le _ _) (norm_nonneg _) (by positivity))
         _≤(R^(n-i)*‖Y‖)*R^i:=by gcongr
         _=‖Y‖*R^n:=by rw [show R^n=R^(n-i)*R^i by rw [←pow_add,I]];ring
  have e:(∑ i ∈ Finset.range (n+1),‖X^(n-i)*Y*X^i‖)≤(n+1:ℕ)*(‖Y‖*R^n):=by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum each
  unfold insert;rw [norm_smul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans e) (by positivity)).trans
  rw [Nat.factorial_succ,Nat.cast_mul];field_simp [Nat.factorial_ne_zero];ring_nf;exact le_rfl
lemma tail_exp (Z:M):HasSum (fun n=>E Z (n+1)) (exp Z-1):=by
  have H:=exp_series_hasSum_exp' (𝕂:=ℂ) Z
  change HasSum (E Z) (exp Z) at H
  have Q:=(hasSum_nat_add_iff' 1).mpr H
  simpa [E] using Q
theorem dexp_hasSum (X Y:M):HasSum (insert X Y) (dexp X Y):=by
  let R:=‖X‖+‖Y‖
  let B (n:ℕ):=‖Y‖*(R^n/n.factorial)
  let funE (n:ℕ) (h:ℂ):=E (X+h • Y) (n+1)
  let funD (n:ℕ) (h:ℂ):=insert (X+h • Y) Y n
  have Bsum:Summable B:=(Real.summable_pow_div_factorial R).mul_left _
  have I (n:ℕ) (h:ℂ):HasDerivAt (funE n) (funD n h) h:=by
    have lin:HasDerivAt (fun z:ℂ=>z • Y) Y h:=by simpa only [id_eq,one_smul] using (hasDerivAt_id h).smul_const Y
    have yh:HasDerivAt (fun z:ℂ=>X+z • Y) Y h:=lin.const_add X
    simpa only [funE,funD,E,insert,Nat.pred_succ,Pi.smul_apply] using (yh.fun_pow' (n+1)).fun_const_smul (((n+1).factorial:ℂ)⁻¹)
  have bound (n:ℕ) (h:ℂ) (hh:h∈Metric.ball (0:ℂ) 1):‖funD n h‖≤B n:=by
    apply insert_bound;apply (norm_add_le _ _).trans;unfold R;rw [norm_smul]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg Y) (mem_ball_zero_iff.mp hh).le) _
  have Z:(0:ℂ)∈Metric.ball 0 1:=Metric.mem_ball_self (by norm_num)
  have H:=hasDerivAt_tsum_of_isPreconnected Bsum Metric.isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected
    (fun n h _=>I n h) bound Z (tail_exp (X+(0:ℂ) • Y)).summable Z
  have e (h:ℂ):∑' n,funE n h=exp (X+h • Y)-1:=(tail_exp _).tsum_eq
  change HasDerivAt (fun z:ℂ=>∑' n,funE n z) (∑' n,funD n 0) 0 at H
  rw [show (fun z:ℂ=>∑' n, funE n z)=(fun z:ℂ=>exp (X+z • Y)-1) from funext e] at H
  have d:=H.add_const 1
  have v:dexp X Y=∑' n,insert X Y n:=by simpa [dexp,funD] using d.deriv
  rw [v];apply Summable.hasSum
  apply Summable.of_norm_bounded Bsum;intro n;simpa [funD] using bound n 0 Z
end AdS5CFT4.Protected.GaugedScalar
#print axioms AdS5CFT4.Protected.GaugedScalar.dexp_hasSum
