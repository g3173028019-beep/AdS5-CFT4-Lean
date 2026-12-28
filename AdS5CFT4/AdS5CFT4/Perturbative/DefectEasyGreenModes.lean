import AdS5CFT4.Perturbative.DefectEasyRadial
import Mathlib.Analysis.Calculus.LHopital

/-! Selected rank-jump k=3 easy off-diagonal scalar:
actual mass eigenvalue 2/z² previously measured from
the finite-color Hessian. Use x=|p| z for the Euclidean
three-dimensional tangential Fourier transform. The
two independent radial solutions for each positive p
have elementary half-integral Bessel order 3/2. Compute
ordinary derivatives and exact Wronskian independently. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectEasy
open Real Filter Set
open scoped Topology

def mode(s x:ℝ):ℝ:=exp (s*x)*(1-s/x)
def modeD(s x:ℝ):ℝ:=exp (s*x)*(s-s^2/x+s/x^2)
def modeDD(s x:ℝ):ℝ:=exp (s*x)*(s^2-s^3/x+2*s^2/x^2-2*s/x^3)

theorem mode_jet(s x:ℝ)(X:0 < x):HasDerivAt (mode s) (modeD s x) x:=by
  have E:HasDerivAt (fun t:ℝ=>exp (s*t)) (exp (s*x)*s) x:=by
    simpa [Function.comp_def] using ((hasDerivAt_exp (s*x)).comp x ((hasDerivAt_id x).const_mul s))
  have F:HasDerivAt (fun t:ℝ=>1-s/t) (s/x^2) x:=by
    convert ((hasDerivAt_inv X.ne').const_mul s).const_sub 1 using 1 <;>
      simp [div_eq_mul_inv] <;> ring
  convert E.mul F using 1
  · rfl
  · unfold modeD
    field_simp [X.ne']
    <;>ring

theorem mode_second(s x:ℝ)(X:0 < x):HasDerivAt (modeD s) (modeDD s x) x:=by
  have E:HasDerivAt (fun t:ℝ=>exp (s*t)) (exp (s*x)*s) x:=by
    simpa [Function.comp_def] using ((hasDerivAt_exp (s*x)).comp x ((hasDerivAt_id x).const_mul s))
  have I:HasDerivAt (fun t:ℝ=>t⁻¹) (-(x⁻¹)^2) x:=by
    convert hasDerivAt_inv X.ne' using 1 <;>ring
  have F:HasDerivAt (fun t:ℝ=>s-s^2/t+s/t^2) (s^2/x^2-2*s/x^3) x:=by
    have D:=(((I.const_mul (s^2)).const_sub s).add ((I.pow 2).const_mul s))
    convert D using 1
    · funext t; simp [div_eq_mul_inv,inv_pow]
    · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      field_simp [X.ne'] <;>ring
  convert E.mul F using 1
  · rfl
  · unfold modeDD
    field_simp [X.ne']
    <;>ring

theorem mode_equation(s x:ℝ)(H:s^2=1)(X:0 < x):
    deriv (deriv (mode s)) x=(1+2/x^2)*mode s x:=by
  have E:deriv (mode s)=ᶠ[𝓝 x] modeD s:=by
    filter_upwards [eventually_gt_nhds X] with y Y
    exact (mode_jet s y Y).deriv
  rw [E.deriv_eq,(mode_second s x X).deriv]
  unfold modeDD mode
  have H3:s^3=s:=by linear_combination s*H
  rw [H,H3]
  field_simp [X.ne']
  <;>ring

def regular(x:ℝ):ℝ:=mode 1 x+mode (-1) x
def decaying(x:ℝ):ℝ:=mode (-1) x
def regularD(x:ℝ):ℝ:=modeD 1 x+modeD (-1) x
def decayingD(x:ℝ):ℝ:=modeD (-1) x

theorem regular_jet(x:ℝ)(X:0 < x):HasDerivAt regular (regularD x) x:=
  (mode_jet 1 x X).add (mode_jet (-1) x X)
theorem decaying_jet(x:ℝ)(X:0 < x):HasDerivAt decaying (decayingD x) x:=
  mode_jet (-1) x X

theorem regular_second(x:ℝ)(X:0 < x):HasDerivAt regularD ((1+2/x^2)*regular x) x:=by
  convert (mode_second 1 x X).add (mode_second (-1) x X) using 1
  · rfl
  · unfold modeDD regular mode
    norm_num
    field_simp [X.ne']
    <;>ring

theorem decaying_second(x:ℝ)(X:0 < x):HasDerivAt decayingD ((1+2/x^2)*decaying x) x:=by
  convert mode_second (-1) x X using 1
  · rfl
  · unfold modeDD decaying mode
    norm_num
    field_simp [X.ne']
    <;>ring

theorem unit_wronskian(x:ℝ)(X:0 < x):
    regular x*decayingD x-regularD x*decaying x= -2:=by
  unfold regular decaying regularD decayingD
  have H:exp x*exp (-x)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  unfold mode modeD
  norm_num
  field_simp [X.ne']
  linear_combination -2*x^3*H

theorem true_k3_mass:c 3=2:=by norm_num [c]
theorem decay_at_infinity:Tendsto decaying atTop (𝓝 0):=by
  have E:=tendsto_exp_neg_atTop_nhds_zero
  have V:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have T:=E.mul (V.const_add 1)
  change Tendsto (fun x=>exp ((-1)*x)*(1-(-1)/x)) atTop (𝓝 0)
  simpa [div_eq_mul_inv,show (1:ℝ)+0=1 by norm_num] using T

#print axioms mode_equation
#print axioms unit_wronskian
#print axioms decay_at_infinity
end AdS5CFT4.Perturbative.DefectEasy
