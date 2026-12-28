import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
/-! Uniform complex Taylor remainder on the damped half-line.
The optical horizon separation is unbounded, so a local exponential
Taylor estimate at fixed separation is insufficient. For Re q>0,
|h|≤Re q/2 uniformly gives a second-order bound independent of the
optical separation. This is a quantitative prerequisite for the
parameter-dependent horizon Volterra operator in sup norm. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex
theorem global_exp_remainder (z:ℂ):
    ‖Complex.exp z-1-z‖≤3*‖z‖^2*Real.exp ‖z‖:=by
  by_cases s:‖z‖≤1
  · have a:=Complex.norm_exp_sub_one_sub_id_le s
    refine a.trans ?_
    have e:1≤Real.exp ‖z‖:=Real.one_le_exp_iff.mpr (norm_nonneg _)
    nlinarith [sq_nonneg ‖z‖,mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr e)]
  · have x:1≤‖z‖:=le_of_lt (lt_of_not_ge s)
    have e:1≤Real.exp ‖z‖:=Real.one_le_exp_iff.mpr (norm_nonneg _)
    have A:‖Complex.exp z-1-z‖≤Real.exp ‖z‖+1+‖z‖:=by
      exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (Complex.norm_exp_le_exp_norm z) (by norm_num))) le_rfl)
    refine A.trans ?_
    have E:‖z‖≤‖z‖^2:=by nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr x)]
    have C:1≤‖z‖^2:=x.trans E
    have P:Real.exp ‖z‖≤‖z‖^2*Real.exp ‖z‖:=by simpa using mul_le_mul_of_nonneg_right C (Real.exp_pos _).le
    have Q:‖z‖^2≤‖z‖^2*Real.exp ‖z‖:=by simpa using mul_le_mul_of_nonneg_left e (sq_nonneg ‖z‖)
    linarith
theorem exp_quadratic_decay {c u:ℝ} (hc:0<c) (hu:0≤u):
    u^2*Real.exp (-c*u)≤2/c^2:=by
  have A:=Real.pow_div_factorial_le_exp (c*u) (mul_nonneg hc.le hu) 2
  norm_num at A
  have B:=mul_le_mul_of_nonneg_right A (Real.exp_pos (-(c*u))).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at B
  have E:((c*u)^2/2)*Real.exp (-(c*u))=c^2/2*(u^2*Real.exp (-c*u)):=by ring_nf
  rw [E] at B
  apply (le_div_iff₀ (pow_pos hc _)).mpr
  linarith
def dampExponent (q:ℂ) (u:ℝ):ℂ:=Complex.exp (-(q*(u:ℂ)))
def dampDerivative (q:ℂ) (u:ℝ):ℂ:=-(u:ℂ)*dampExponent q u
theorem damp_norm (q:ℂ) (u:ℝ):‖dampExponent q u‖=Real.exp (-q.re*u):=by
  unfold dampExponent;rw [Complex.norm_exp];congr 1;simp [Complex.mul_re]
theorem damp_derivative_bound {q:ℂ} (hq:0<q.re) {u:ℝ} (hu:0≤u):
    ‖dampDerivative q u‖≤1/q.re:=by
  unfold dampDerivative;rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu,damp_norm]
  have A:=Real.pow_div_factorial_le_exp (q.re*u) (mul_nonneg hq.le hu) 1
  norm_num at A
  have B:=mul_le_mul_of_nonneg_right A (Real.exp_pos (-(q.re*u))).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at B
  apply (le_div_iff₀ hq).mpr
  have E:u*Real.exp (-q.re*u)*q.re=(q.re*u)*Real.exp (-(q.re*u)):=by ring_nf
  rw [E];exact B
theorem uniform_damp_remainder {q h:ℂ} (hq:0<q.re) (hh:‖h‖≤q.re/2)
    {u:ℝ} (hu:0≤u):
    ‖dampExponent (q+h) u-dampExponent q u-h*dampDerivative q u‖≤24*‖h‖^2/(q.re)^2:=by
  let z:ℂ:= -(h*(u:ℂ))
  have E:dampExponent (q+h) u-dampExponent q u-h*dampDerivative q u=
      dampExponent q u*(Complex.exp z-1-z):=by
    simp only [dampDerivative,dampExponent,z]
    rw [add_mul,neg_add,Complex.exp_add];ring
  have Z:‖z‖=‖h‖*u:=by unfold z;rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  have A:=global_exp_remainder z
  rw [E,norm_mul,damp_norm]
  refine (mul_le_mul_of_nonneg_left A (Real.exp_pos _).le).trans ?_
  rw [Z]
  have m: -q.re*u+‖h‖*u≤ -(q.re/2)*u:=by nlinarith [mul_le_mul_of_nonneg_right hh hu]
  have F:Real.exp (-q.re*u)*Real.exp (‖h‖*u)≤Real.exp (-(q.re/2)*u):=by rw [←Real.exp_add];exact Real.exp_le_exp.mpr m
  calc _=3*‖h‖^2*u^2*(Real.exp (-q.re*u)*Real.exp (‖h‖*u)):=by ring
    _≤3*‖h‖^2*u^2*Real.exp (-(q.re/2)*u):=mul_le_mul_of_nonneg_left F (by positivity)
    _=3*‖h‖^2*(u^2*Real.exp (-(q.re/2)*u)):=by ring
    _≤3*‖h‖^2*(2/(q.re/2)^2):=mul_le_mul_of_nonneg_left (exp_quadratic_decay (by positivity) hu) (by positivity)
    _=_:=by field_simp [hq.ne'];ring
#print axioms uniform_damp_remainder
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

