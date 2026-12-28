import AdS5CFT4.Moduli.D3AngularProjection

/-! The normalized projected incoming plane wave really solves the
regular free six-dimensional radial equation. Its equation follows by
angular integration by parts, not by spherical Bessel nomenclature. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Plane
open Complex Real Filter Set MeasureTheory
open scoped Topology
def prim (x θ:ℝ):ℂ:=I*(Real.sin θ:ℂ)^5*Complex.exp (I*(x:ℂ)*(Real.cos θ:ℂ))
def residual(x θ:ℝ):ℂ:=(x:ℂ)*s 2 x θ+5*s 1 x θ+(x:ℂ)*s 0 x θ
theorem residue_jet (x θ:ℝ):HasDerivAt (prim x) (residual x θ) θ:=by
  have si:=(Real.hasDerivAt_sin θ).ofReal_comp
  have co:=(Real.hasDerivAt_cos θ).ofReal_comp
  have inside:HasDerivAt (fun t:ℝ↦I*(x:ℂ)*(Real.cos t:ℂ)) (I*(x:ℂ)*(-((Real.sin θ):ℂ))) θ :=by
    simpa using co.const_mul (I*(x:ℂ))
  have dj:=((si.fun_pow 5).const_mul I).fun_mul inside.cexp
  have circle:(Real.sin θ:ℂ)^2+(Real.cos θ:ℂ)^2=1:=by exact_mod_cast Real.sin_sq_add_cos_sq θ
  apply dj.congr_deriv
  simp only [residual,s,weight,Complex.ofReal_pow,pow_zero,pow_one,mul_one]
  linear_combination (norm:=ring_nf)
    (((Real.sin θ:ℂ)^4)*(x:ℂ)*Complex.exp (I*(x:ℂ)*(Real.cos θ:ℂ)))*circle+
    (-(Real.sin θ:ℂ)^4*(x:ℂ)*((Real.sin θ:ℂ)^2+(Real.cos θ:ℂ)^2)*
      Complex.exp (I*(x:ℂ)*(Real.cos θ:ℂ)))*Complex.I_sq

theorem regular_wave (x:ℝ): (x:ℂ)*av 2 x+5*av 1 x+(x:ℂ)*av 0 x=0 :=by
  have cr:Continuous (residual x):=by
    unfold residual;exact ((continuous_const.mul (sct 2 x)).add (continuous_const.mul (sct 1 x))).add (continuous_const.mul (sct 0 x))
  have ft:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun t _↦residue_jet x t)
    (cr.intervalIntegrable ..)
  simp only [prim,Real.sin_pi,Real.sin_zero,Complex.ofReal_zero,zero_pow (by decide:5≠0),mul_zero,zero_mul,sub_zero] at ft
  have c0:=((sct 0 x).intervalIntegrable (μ:=volume) 0 π).const_mul (x:ℂ)
  have c1:=((sct 1 x).intervalIntegrable (μ:=volume) 0 π).const_mul (5:ℂ)
  have c2:=((sct 2 x).intervalIntegrable (μ:=volume) 0 π).const_mul (x:ℂ)
  have ci:IntervalIntegrable (fun t↦(x:ℂ)*s 2 x t+5*s 1 x t) volume 0 π:=c2.add c1
  unfold residual at ft
  rw [intervalIntegral.integral_add ci c0,intervalIntegral.integral_add c2 c1] at ft
  simp only [intervalIntegral.integral_const_mul] at ft
  unfold av
  linear_combination (norm:=ring_nf) (1/(mass:ℂ))*ft

#print axioms regular_wave
end AdS5CFT4.Moduli.Absorb.Plane
