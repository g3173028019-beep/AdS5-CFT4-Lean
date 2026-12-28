import Mathlib
/-! Actual non-integer Bose periods, extending the generic Gamma/geometric
argument previously used for the integral-degree BES thermal moments.
This is needed at the semicircle square-root spectral edge; the earlier
integer zeta moments do not evaluate this fractional period. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace AdS5CFT4.Localization.BoseMoment
def zTerm (a:ℝ)(n:ℕ):ℝ:=(((n:ℝ)+1)^a)⁻¹
def zeta (a:ℝ):ℝ:=∑'n,zTerm a n
def mode (a:ℝ)(n:ℕ)(x:ℝ):ℝ:=x^(a-1)*exp (-(((n:ℝ)+1)*x))
def bose (a x:ℝ):ℝ:=x^(a-1)/(exp x-1)
theorem zeta_sum {a:ℝ}(A:1<a):Summable (zTerm a):=by
  have H:=Real.summable_nat_rpow_inv.mpr A
  have J:=H.comp_injective (i:=fun n:ℕ↦n+1) (fun i j h↦by dsimp at h;omega)
  change Summable (fun n:ℕ↦(((n:ℝ)+1)^a)⁻¹)
  simpa [Function.comp_def] using J
theorem zeta_pos {a:ℝ}(A:1<a):0<zeta a:=by
  exact (zeta_sum A).tsum_pos (fun n↦by unfold zTerm;positivity) 0 (by simp [zTerm])
theorem mode_eval {a:ℝ}(A:0<a)(n:ℕ):
    (∫x in Ioi (0:ℝ),mode a n x)=Gamma a*zTerm a n:=by
  unfold mode zTerm
  rw [integral_rpow_mul_exp_neg_mul_Ioi A (by positivity)]
  rw [one_div,Real.inv_rpow (by positivity : 0≤(n:ℝ)+1),mul_comm]
theorem mode_sum {x:ℝ}(X:0<x)(a:ℝ):HasSum (fun n↦mode a n x) (bose a x):=by
  let q:=exp (-x)
  have P:0<q:=exp_pos _
  have L:q<1:=exp_lt_one_iff.mpr (by linarith)
  have M(n:ℕ):x^(a-1)*q*q^n=mode a n x:=by
    unfold mode q;rw [←exp_natCast_mul,mul_assoc,←exp_add];congr 2;ring
  have E:=(hasSum_geometric_of_lt_one P.le L).mul_left (x^(a-1)*q)
  simp_rw [M] at E
  convert E using 1
  unfold bose q;rw [exp_neg]
  have H:1<exp x:=one_lt_exp_iff.mpr X
  field_simp <;> ring
theorem eval {a:ℝ}(A:1<a):
    (∫x in Ioi (0:ℝ),bose a x)=Gamma a*zeta a:=by
  have P:0<a:=by linarith
  have I(n:ℕ):IntegrableOn (mode a n) (Ioi (0:ℝ)):=by
    apply Integrable.of_integral_ne_zero;rw [mode_eval P];unfold zTerm;positivity
  have J(n:ℕ):(∫x in Ioi (0:ℝ),‖mode a n x‖)=Gamma a*zTerm a n:=by
    rw [←mode_eval P];apply setIntegral_congr_fun measurableSet_Ioi;intro x X
    change ‖mode a n x‖=mode a n x
    rw [Real.norm_eq_abs,abs_of_nonneg];unfold mode;positivity [X.out]
  have H:=hasSum_integral_of_summable_integral_norm I (by simpa only [J] using ((zeta_sum A).mul_left (Gamma a)))
  have E:(∫x in Ioi (0:ℝ),∑'n,mode a n x)=∫x in Ioi (0:ℝ),bose a x:=
    setIntegral_congr_fun measurableSet_Ioi (fun x X↦(mode_sum X a).tsum_eq)
  rw [E] at H;simp only [mode_eval P] at H
  exact H.unique ((zeta_sum A).hasSum.mul_left (Gamma a))
theorem L1 {a:ℝ}(A:1<a):IntegrableOn (bose a) (Ioi (0:ℝ)):=by
  apply Integrable.of_integral_ne_zero;rw [eval A];exact mul_ne_zero (Gamma_pos_of_pos (by linarith)).ne' (zeta_pos A).ne'
theorem half_eval:(∫x in Ioi (0:ℝ),sqrt x/(exp x-1))=sqrt π/2*zeta (3/2):=by
  have H:=eval (a:=3/2) (by norm_num)
  rw [show (3/2:ℝ)=1/2+1 by ring,Gamma_add_one (by norm_num:((1/2:ℝ))≠0),Gamma_one_half_eq] at H
  convert H using 1
  · apply setIntegral_congr_fun measurableSet_Ioi;intro x X
    unfold bose;change sqrt x/(exp x-1)=x^(1/2+1-1:ℝ)/(exp x-1)
    rw [show (1/2+1-1:ℝ)=1/2 by ring,sqrt_eq_rpow]
  · ring_nf
#print axioms eval
#print axioms half_eval
end AdS5CFT4.Localization.BoseMoment
