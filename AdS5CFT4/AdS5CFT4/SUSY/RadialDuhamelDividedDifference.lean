import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Literal scalar real transition kernel from the two-sided
Euclidean transfer. It is finite at coincident energies and
has a simple positive bound for arbitrary nonnegative radial
time, without any inverse-gap hypothesis. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open Real MeasureTheory Set intervalIntegral

def transitionKernel(τ x y:ℝ):ℝ:=
  τ*(∫s in (0:ℝ)..1,Real.exp (-τ*((1-s)*x+s*y)))

lemma actual_transition_exp_jet(τ x y s:ℝ):
    HasDerivAt (fun u:ℝ=>Real.exp (-τ*((1-u)*x+u*y)))
      (τ*(x-y)*Real.exp (-τ*((1-s)*x+s*y))) s:=by
  have D:HasDerivAt (fun u:ℝ=>1-u) (-1) s:=(hasDerivAt_id s).const_sub 1
  have E:=(((D.mul_const x).add ((hasDerivAt_id s).mul_const y)).const_mul (-τ)).exp
  convert E using 1
  · funext u
    simp only [Pi.add_apply,id_eq]
  · simp only [Pi.add_apply,id_eq,one_mul]
    ring

theorem transitionKernel_divided_difference(τ x y:ℝ)(H:x≠y):
    transitionKernel τ x y=(Real.exp (-τ*y)-Real.exp (-τ*x))/(x-y):=by
  have C:Continuous (fun s:ℝ=>τ*(x-y)*Real.exp (-τ*((1-s)*x+s*y))):=by fun_prop
  have D:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _=>actual_transition_exp_jet τ x y s) (C.intervalIntegrable 0 1)
  simp only [intervalIntegral.integral_const_mul,sub_self,sub_zero,zero_mul,one_mul,
    zero_add,add_zero] at D
  unfold transitionKernel
  apply (eq_div_iff (sub_ne_zero.mpr H)).mpr
  calc
    _=τ*(x-y)*(∫s in (0:ℝ)..1,Real.exp (-τ*((1-s)*x+s*y))):=by ring
    _=_:=D

theorem transitionKernel_equal(τ x:ℝ):transitionKernel τ x x=τ*Real.exp (-τ*x):=by
  unfold transitionKernel
  simp_rw [show ∀s:ℝ,(1-s)*x+s*x=x by intro s;ring]
  simp [intervalIntegral.integral_const]

theorem transitionKernel_nonneg(τ x y:ℝ)(hτ:0≤τ):0≤transitionKernel τ x y:=by
  unfold transitionKernel
  exact mul_nonneg hτ (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>Real.exp_nonneg _))

theorem transitionKernel_upper(τ x y a:ℝ)(hτ:0≤τ)(hx:a≤x)(hy:a≤y):
    transitionKernel τ x y≤τ*Real.exp (-τ*a):=by
  have C:Continuous (fun s:ℝ=>Real.exp (-τ*((1-s)*x+s*y))):=by fun_prop
  have B: (∫s in (0:ℝ)..1,Real.exp (-τ*((1-s)*x+s*y)))≤
      ∫_s in (0:ℝ)..1,Real.exp (-τ*a):=by
    apply intervalIntegral.integral_mono_on zero_le_one (C.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)
    intro s hs
    apply Real.exp_le_exp.mpr
    have H:a≤(1-s)*x+s*y:=by
      have X:=mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs.2)
      have Y:=mul_le_mul_of_nonneg_left hy hs.1
      linarith
    exact mul_le_mul_of_nonpos_left H (neg_nonpos.mpr hτ)
  unfold transitionKernel
  apply mul_le_mul_of_nonneg_left _ hτ
  simpa [intervalIntegral.integral_const] using B

#print axioms transitionKernel_divided_difference
#print axioms transitionKernel_equal
#print axioms transitionKernel_upper
end AdS5CFT4.SUSY.RadialDuhamel
