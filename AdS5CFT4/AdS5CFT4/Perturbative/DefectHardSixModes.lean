import Mathlib

/-! Real Euclidean radial Green equation for the selected hard
collective spin-one flavor singlet, m²=6 (AdS4 scalar mass −2+6=4,
Δ=4, ν=5/2). The physical quadratic mass is independently measured
by the hard scalar Hessian. Here construct elementary modes, exact
ordinary differential equation and Wronskian; not a guessed spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectCorrelator.HardSix
open Real Set Filter
open scoped Topology Interval

def mode(s x:ℝ):ℝ:=exp (s*x)*(1-3*s/x+3/x^2)
def modeD(s x:ℝ):ℝ:=exp (s*x)*(s-3*s^2/x+6*s/x^2-6/x^3)
def modeDD(s x:ℝ):ℝ:=exp (s*x)*(s^2-3*s^3/x+9*s^2/x^2-18*s/x^3+18/x^4)

theorem mode_jet(s x:ℝ)(X:0<x):HasDerivAt (mode s) (modeD s x) x:=by
  have E:HasDerivAt (fun t:ℝ=>exp (s*t)) (exp (s*x)*s) x:=by
    simpa [Function.comp_def] using ((hasDerivAt_exp (s*x)).comp x ((hasDerivAt_id x).const_mul s))
  have I:HasDerivAt (fun t:ℝ=>t⁻¹) (-(x⁻¹)^2) x:=by
    convert hasDerivAt_inv X.ne' using 1 <;>ring
  have T:=(((I.const_mul (3*s)).const_sub 1).add ((I.pow 2).const_mul 3))
  have F:HasDerivAt (fun t:ℝ=>1-3*s/t+3/t^2) (3*s/x^2-6/x^3) x:=by
    convert T using 1
    · funext t;simp [div_eq_mul_inv,inv_pow]
    · simp only [Nat.reduceSub,pow_one]
      field_simp [X.ne'] <;>ring
  convert E.mul F using 1
  · rfl
  · unfold modeD
    field_simp [X.ne'] <;>ring

theorem mode_second(s x:ℝ)(X:0<x):HasDerivAt (modeD s) (modeDD s x) x:=by
  have E:HasDerivAt (fun t:ℝ=>exp (s*t)) (exp (s*x)*s) x:=by
    simpa [Function.comp_def] using ((hasDerivAt_exp (s*x)).comp x ((hasDerivAt_id x).const_mul s))
  have I:HasDerivAt (fun t:ℝ=>t⁻¹) (-(x⁻¹)^2) x:=by
    convert hasDerivAt_inv X.ne' using 1 <;>ring
  have T:=(((I.const_mul (3*s^2)).const_sub s).add ((I.pow 2).const_mul (6*s))).sub ((I.pow 3).const_mul 6)
  have F:HasDerivAt (fun t:ℝ=>s-3*s^2/t+6*s/t^2-6/t^3)
      (3*s^2/x^2-12*s/x^3+18/x^4) x:=by
    convert T using 1
    · funext t;simp [div_eq_mul_inv,inv_pow]
    · simp only [Nat.reduceSub,pow_one]
      field_simp [X.ne'] <;>ring
  convert E.mul F using 1
  · rfl
  · unfold modeDD
    field_simp [X.ne'] <;>ring

theorem mode_equation(s x:ℝ)(S:s^2=1)(X:0<x):
    deriv (deriv (mode s)) x=(1+6/x^2)*mode s x:=by
  have E:deriv (mode s)=ᶠ[𝓝 x] modeD s:=by
    filter_upwards [eventually_gt_nhds X] with y Y
    exact (mode_jet s y Y).deriv
  rw [E.deriv_eq,(mode_second s x X).deriv]
  unfold modeDD mode
  have H:s^3=s:=by linear_combination s*S
  rw [S,H]
  field_simp [X.ne'] <;>ring

def regular(x:ℝ):ℝ:=mode 1 x-mode (-1) x
def decay(x:ℝ):ℝ:=mode (-1) x
def regularD(x:ℝ):ℝ:=modeD 1 x-modeD (-1) x
def decayD(x:ℝ):ℝ:=modeD (-1) x

theorem regular_jet(x:ℝ)(X:0<x):HasDerivAt regular (regularD x) x:=
  (mode_jet 1 x X).sub (mode_jet (-1) x X)

theorem decay_jet(x:ℝ)(X:0<x):HasDerivAt decay (decayD x) x:=mode_jet (-1) x X

theorem regular_second(x:ℝ)(X:0<x):
    HasDerivAt regularD ((1+6/x^2)*regular x) x:=by
  convert (mode_second 1 x X).sub (mode_second (-1) x X) using 1
  · rfl
  · unfold regular mode modeDD
    norm_num
    field_simp [X.ne'] <;>ring

theorem decay_second(x:ℝ)(X:0<x):
    HasDerivAt decayD ((1+6/x^2)*decay x) x:=by
  convert mode_second (-1) x X using 1
  · rfl
  · unfold modeDD decay mode
    norm_num
    field_simp [X.ne'] <;>ring

theorem Wronskian(x:ℝ)(X:0<x):regular x*decayD x-regularD x*decay x= -2:=by
  have E:exp x*exp (-x)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  unfold regular decay regularD decayD mode modeD
  norm_num
  field_simp [X.ne']
  linear_combination -2*x^5*E

theorem decay_positive(x:ℝ)(X:0<x):0<decay x:=by
  unfold decay mode
  rw [show 1-3*(-1:ℝ)/x+3/x^2=1+3/x+3/x^2 by ring]
  positivity

#print axioms mode_equation
#print axioms regular_second
#print axioms Wronskian
end AdS5CFT4.Perturbative.DefectCorrelator.HardSix
