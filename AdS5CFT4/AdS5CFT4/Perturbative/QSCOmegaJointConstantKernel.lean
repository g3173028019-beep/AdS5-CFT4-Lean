import AdS5CFT4.Perturbative.QSCOmegaJointResidualLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Constant-density part of the genuine complex Cauchy integral,
using the literal real logarithm and Poisson arctangent primitives.
The upper-bank limit is joint in the tangential and normal
coordinates, with the correct -iπ sign. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open AdS5CFT4.Protected.ScalarKL (poisson)
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

def upperParam:Set (ℝ×ℝ):={p|0<p.2}

theorem cauchy_kernel_split(x y e:ℝ)(E:0<e):
    (((x:ℂ)+I*(e:ℂ))-(y:ℂ))⁻¹=(Omega.regKernel e x y:ℂ)-I*(poisson e (y-x):ℂ):=by
  have D:((x:ℂ)+I*(e:ℂ)-(y:ℂ))≠0:=by
    intro H
    have T:=congrArg Complex.im H
    simp [Complex.add_im,Complex.sub_im,Complex.mul_im,E.ne'] at T
  have N:(x-y)^2+e^2≠0:=by positivity
  have M:(y-x)^2+e^2≠0:=by positivity
  unfold Omega.regKernel poisson
  push_cast
  field_simp [D,show ((x:ℂ)-(y:ℂ))^2+(e:ℂ)^2≠0 by exact_mod_cast N,
    show ((y:ℂ)-(x:ℂ))^2+(e:ℂ)^2≠0 by exact_mod_cast M]
  ring_nf
  simp [I_sq] <;>ring

theorem poisson_const_jet(x y e:ℝ)(E:0<e):
    HasDerivAt (fun y:ℝ=>Real.arctan ((y-x)/e)) (poisson e (y-x)) y:=by
  have A:HasDerivAt (fun t:ℝ=>(t-x)/e) (1/e) y:=
    ((hasDerivAt_id y).sub_const x).div_const e
  have H:HasDerivAt (fun t:ℝ=>Real.arctan ((t-x)/e))
      (1/(1+((y-x)/e)^2)*(1/e)) y:=(Real.hasDerivAt_arctan _).comp y A
  apply H.congr_deriv
  unfold poisson
  have N:(y-x)^2+e^2≠0:=by positivity
  have M:1+((y-x)/e)^2≠0:=by positivity
  field_simp [E.ne',N,M]
  ring

theorem poisson_const_integral(a b x e:ℝ)(A:a≤b)(E:0<e):
    ∫y in Icc a b,poisson e (y-x)=Real.arctan ((b-x)/e)-Real.arctan ((a-x)/e):=by
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun y _=>poisson_const_jet x y e E) ((Omega.poisson_cont e x E).intervalIntegrable _ _)
  rwa [intervalIntegral.integral_of_le A,←integral_Icc_eq_integral_Ioc] at H

def scalarCauchyConst(a b x e:ℝ):ℂ:=
  ∫y in Icc a b,(((x:ℂ)+I*(e:ℂ))-(y:ℂ))⁻¹

theorem scalar_cauchy_const_exact(a b x e:ℝ)(A:a≤b)(E:0<e):
    scalarCauchyConst a b x e=
      (((Real.log ((x-a)^2+e^2)-Real.log ((x-b)^2+e^2))/2:ℝ):ℂ)-
        I*((Real.arctan ((b-x)/e)-Real.arctan ((a-x)/e):ℝ):ℂ):=by
  unfold scalarCauchyConst
  simp_rw [cauchy_kernel_split x _ e E]
  have L:IntegrableOn (fun y=>(Omega.regKernel e x y:ℂ)) (Icc a b):=
    (Complex.continuous_ofReal.comp (Omega.regKernel_cont e x E)).continuousOn.integrableOn_Icc
  have R:IntegrableOn (fun y=>(poisson e (y-x):ℂ)) (Icc a b):=
    (Complex.continuous_ofReal.comp (Omega.poisson_cont e x E)).continuousOn.integrableOn_Icc
  rw [integral_sub L (R.const_mul I),integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,
    Omega.regKernel_integral a b x e A E,poisson_const_integral a b x e A E]

theorem upperParam_snd_tendsto(x:ℝ):
    Tendsto (Prod.snd:ℝ×ℝ→ℝ) (𝓝[upperParam] (x,0)) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
  · exact continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · exact self_mem_nhdsWithin

#print axioms scalar_cauchy_const_exact
end AdS5CFT4.Perturbative.QSC.MixedQ
