import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! # Ordinary real Bessel modes in the BES coefficient.
The input Bessel functions are defined by their standard Fourier
integrals on the real circle; the two needed Poisson-type kernels are
derived by actual integration by parts. This is not the modified I
Bessel function from circular Wilson localization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
def rawJ (n:ℕ) (x:ℝ):ℝ:=∫θ in (0:ℝ)..π,sin θ^(2*n)*cos (2*x*cos θ)
def j1Scaled (x:ℝ):ℝ:=(2/π)*rawJ 1 x
def j2Scaled (x:ℝ):ℝ:=(4/(3*π))*rawJ 2 x
def bessel1 (x:ℝ):ℝ:=(1/π)*(∫θ in (0:ℝ)..π,cos θ*sin (2*x*cos θ))
def bessel2 (x:ℝ):ℝ:= -(1/π)*(∫θ in (0:ℝ)..π,cos (2*θ)*cos (2*x*cos θ))
theorem cosArg_der (x θ:ℝ):HasDerivAt (fun y=>2*x*cos y) (-(2*x*sin θ)) θ:=by
  convert (Real.hasDerivAt_cos θ).const_mul (2*x) using 1 <;>ring
theorem first_IBP (x:ℝ):
    (∫θ in (0:ℝ)..π,cos θ*sin (2*x*cos θ))=2*x*rawJ 1 x:=by
  have D(θ:ℝ):HasDerivAt (fun y=>sin y*sin (2*x*cos y))
      (cos θ*sin (2*x*cos θ)-(2*x)*(sin θ^2*cos (2*x*cos θ))) θ:=by
    convert (Real.hasDerivAt_sin θ).mul (cosArg_der x θ).sin using 1 <;>ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun y _=>D y)
    ((show Continuous (fun θ=>cos θ*sin (2*x*cos θ)-(2*x)*(sin θ^2*cos (2*x*cos θ))) by fun_prop).intervalIntegrable _ _)
  simp only [sin_zero,sin_pi,zero_mul,sub_self] at E
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun θ=>cos θ*sin (2*x*cos θ)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun θ=>(2*x)*(sin θ^2*cos (2*x*cos θ))) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at E
  unfold rawJ;norm_num;linear_combination E
theorem triple_IBP (x:ℝ):
    3*(∫θ in (0:ℝ)..π,sin θ^2*cos θ*sin (2*x*cos θ))=2*x*rawJ 2 x:=by
  have D(θ:ℝ):HasDerivAt (fun y=>sin y^3*sin (2*x*cos y))
      (3*(sin θ^2*cos θ*sin (2*x*cos θ))-(2*x)*(sin θ^4*cos (2*x*cos θ))) θ:=by
    convert ((Real.hasDerivAt_sin θ).pow 3).mul (cosArg_der x θ).sin using 1 <;>simp only [Pi.pow_apply] <;>ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun y _=>D y)
    ((show Continuous (fun θ=>3*(sin θ^2*cos θ*sin (2*x*cos θ))-(2*x)*(sin θ^4*cos (2*x*cos θ))) by fun_prop).intervalIntegrable _ _)
  simp only [sin_zero,sin_pi,zero_pow (by decide : 3≠0),zero_mul,sub_self] at E
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun θ=>3*(sin θ^2*cos θ*sin (2*x*cos θ))) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun θ=>(2*x)*(sin θ^4*cos (2*x*cos θ))) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at E
  unfold rawJ;norm_num;linear_combination E
theorem second_IBP (x:ℝ):
    (∫θ in (0:ℝ)..π,cos (2*θ)*cos (2*x*cos θ))=
      -(2*x)*(∫θ in (0:ℝ)..π,sin θ^2*cos θ*sin (2*x*cos θ)):=by
  have D(θ:ℝ):HasDerivAt (fun y=>sin (2*y)*cos (2*x*cos y))
      (2*(cos (2*θ)*cos (2*x*cos θ))+4*x*(sin θ^2*cos θ*sin (2*x*cos θ))) θ:=by
    have J:=((hasDerivAt_id' θ).const_mul (2:ℝ)).sin
    convert J.mul (cosArg_der x θ).cos using 1
    rw [Real.sin_two_mul];ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun y _=>D y)
    ((show Continuous (fun θ=>2*(cos (2*θ)*cos (2*x*cos θ))+4*x*(sin θ^2*cos θ*sin (2*x*cos θ))) by fun_prop).intervalIntegrable _ _)
  simp only [mul_zero,sin_zero,Real.sin_two_pi,zero_mul,sub_self] at E
  rw [intervalIntegral.integral_add
    ((show Continuous (fun θ=>2*(cos (2*θ)*cos (2*x*cos θ))) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun θ=>4*x*(sin θ^2*cos θ*sin (2*x*cos θ))) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at E
  linear_combination E/2
theorem bessel1_poisson (x:ℝ):bessel1 x=x*j1Scaled x:=by
  rw [bessel1,first_IBP,j1Scaled];ring
theorem bessel2_poisson (x:ℝ):bessel2 x=x^2*j2Scaled x:=by
  unfold bessel2 j2Scaled
  rw [second_IBP]
  have E:=triple_IBP x
  linear_combination ((2*x)/(3*π))*E
theorem sin2_period:(∫θ in (0:ℝ)..π,sin θ^2)=π/2:=by simp
theorem sin4_period:(∫θ in (0:ℝ)..π,sin θ^4)=3*π/8:=by
  rw [show 4=2+2 by norm_num,integral_sin_pow,sin2_period];simp <;>ring
theorem sin6_period:(∫θ in (0:ℝ)..π,sin θ^6)=5*π/16:=by
  rw [show 6=4+2 by norm_num,integral_sin_pow,sin4_period];simp <;>ring
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.bessel1_poisson
#print axioms AdS5CFT4.Perturbative.BES.bessel2_poisson
