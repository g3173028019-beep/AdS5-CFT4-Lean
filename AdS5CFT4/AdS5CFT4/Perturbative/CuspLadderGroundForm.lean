import AdS5CFT4.Perturbative.CuspLadderGround
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Actual square integrability and the ground-state
factorization of the selected Schrödinger problem.
The sharp bottom is certified on regular compact-interval
Dirichlet test functions (and hence on the usual form closure,
if one supplies that operator-domain construction). -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real MeasureTheory Set intervalIntegral

theorem ground_cont(v:ℝ):Continuous (ground v):=
  continuous_iff_continuousAt.mpr (fun x=>(ground_deriv v x).continuousAt)
theorem q_cont(v:ℝ):Continuous (q v):=
  continuous_iff_continuousAt.mpr (fun x=>(q_deriv v x).continuousAt)
theorem q1_cont(v:ℝ):Continuous (q1 v):=by
  unfold q1
  have H:Continuous (fun x:ℝ=>cosh (x/2)):=
    continuous_cosh.comp (continuous_id.div_const 2)
  apply continuous_const.div ((H.pow 2).const_mul 4)
  intro x
  change (4:ℝ)*cosh (x/2)^2≠0
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (cosh_pos _).ne')

theorem cosh_log_bound(x:ℝ):x/2-log 2≤log (cosh (x/2)):=by
  calc
    _=log (exp (x/2)/2):=by rw [Real.log_div (exp_pos _).ne' (by norm_num),Real.log_exp]
    _≤_:=by
      apply Real.log_le_log (by positivity)
      rw [Real.cosh_eq]
      linarith [exp_pos (-(x/2))]

theorem ground_even(v x:ℝ):ground v (-x)=ground v x:=by
  unfold ground
  rw [show -x/2=-(x/2) by ring,Real.cosh_neg]

theorem positive_tail(v x:ℝ)(V:0<v):
    (ground v x)^2≤exp (2*v*log 2)*exp (-v*x):=by
  unfold ground
  rw [←Real.exp_add,←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg V.le (sub_nonneg.mpr (cosh_log_bound x))]

theorem negative_tail(v x:ℝ)(V:0<v):
    (ground v x)^2≤exp (2*v*log 2)*exp (v*x):=by
  have H:=positive_tail v (-x) V
  rw [ground_even] at H
  convert H using 2 <;>ring

theorem ground_integrable(v:ℝ)(V:0<v):
    Integrable (fun x:ℝ=>(ground v x)^2):=by
  have C:Continuous (fun x:ℝ=>(ground v x)^2):=(ground_cont v).pow 2
  have P:IntegrableOn (fun x:ℝ=>(ground v x)^2) (Ioi 0):=by
    apply (((integrableOn_exp_mul_Ioi (a:= -v) (neg_lt_zero.mpr V) 0).const_mul
      (exp (2*v*log 2))).mono' C.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact positive_tail v x V
  have N:IntegrableOn (fun x:ℝ=>(ground v x)^2) (Iic 0):=by
    apply (((integrableOn_exp_mul_Iic (a:=v) V 0).const_mul
      (exp (2*v*log 2))).mono' C.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact negative_tail v x V
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  exact ⟨N,P⟩

/-- Finite interval identity: the integration-by-parts
boundary term genuinely vanishes for Dirichlet test
functions. This proves a lower quadratic-form bound, not
a guessed ordering of formal eigenvalues. -/
theorem ground_form(κ a b:ℝ)(f f1:ℝ→ℝ)
    (D:∀x,HasDerivAt f (f1 x) x)(C:Continuous f1)
    (K:0≤κ)(H:a≤b)(A:f a=0)(B:f b=0):
    0≤∫x in a..b,(f1 x)^2-kernel κ 0 (x,0)*(f x)^2+
      ((nu κ)^2/4)*(f x)^2:=by
  let v:=nu κ
  have F:Continuous f:=continuous_iff_continuousAt.mpr (fun x=>(D x).continuousAt)
  have J:∀x,HasDerivAt (fun t=>q v t*(f t)^2)
      (q1 v x*(f x)^2+2*q v x*f x*f1 x) x:=by
    intro x
    convert (q_deriv v x).mul ((D x).pow 2) using 1 <;>simp only [Pi.pow_apply] <;>ring
  have L:Continuous (fun x=>q1 v x*(f x)^2+2*q v x*f x*f1 x):=
    ((q1_cont v).mul (F.pow 2)).add
      ((((q_cont v).const_mul 2).mul F).mul C)
  have E:(∫x in a..b,q1 v x*(f x)^2+2*q v x*f x*f1 x)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>J x) (L.intervalIntegrable _ _)]
    simp [A,B]
  have Q:Continuous (fun x=>(f1 x+q v x*f x)^2):=
    (C.add ((q_cont v).mul F)).pow 2
  have I:0≤∫x in a..b,(f1 x+q v x*f x)^2:=
    intervalIntegral.integral_nonneg H (fun x _=>sq_nonneg _)
  have W: (fun x=>(f1 x)^2-kernel κ 0 (x,0)*(f x)^2+
      ((nu κ)^2/4)*(f x)^2) =
      (fun x=>(f1 x+q v x*f x)^2-(q1 v x*(f x)^2+2*q v x*f x*f1 x)):=by
    funext x
    have Z:=potential_factor κ x K
    change q v x^2-q1 v x=v^2/4-kernel κ 0 (x,0) at Z
    change (f1 x)^2-kernel κ 0 (x,0)*(f x)^2+(v^2/4)*(f x)^2=_
    linear_combination -(f x)^2*Z
  rw [W,intervalIntegral.integral_sub (Q.intervalIntegrable _ _) (L.intervalIntegrable _ _),E,sub_zero]
  exact I

#print axioms ground_integrable
#print axioms ground_form
end AdS5CFT4.Perturbative.CuspLadder
