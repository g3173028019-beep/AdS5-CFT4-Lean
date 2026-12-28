import AdS5CFT4.Perturbative.QSCGluingMeasuredQuadratic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! True parameter-continuity of integrals over the
moving physical short cut. Variable interval is
rescaled by its actual Jacobian 2g to [-1,1]. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Gluing
open Set MeasureTheory Complex
open scoped ComplexConjugate

variable {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]

theorem actual_scaled_cut_integral(g:ℝ)(G:0<g)(f:ℝ  →  F):
    (∫ t in cutInterval g,f t)=(2*g) • (∫s in Icc (-1:ℝ) 1,f (2*g*s)):=by
  unfold cutInterval
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (show -2*g≤2*g by linarith)]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  rw [intervalIntegral.smul_integral_comp_mul_left]
  congr 1 <;>ring

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem cut_integral_param (g:E  →  ℝ)(G:Continuous g)(Pos:∀x,0<g x)(f:E  →  ℝ  →  F)
    (H:Continuous (fun q:E × ℝ => f q.1 (2*g q.1*q.2))):
    Continuous (fun x => ∫t in cutInterval (g x),f x t):=by
  let V:E  →  F:=fun x => ∫s in Icc (-1:ℝ) 1,f x (2*g x*s)
  have C:Continuous V:=continuous_parametric_integral_of_continuous
    (μ:=volume) (f:=fun x s => f x (2*g x*s)) H isCompact_Icc
  have A:Continuous (fun x:E => 2*g x):=continuous_const.mul G
  convert A.smul C using 1
  funext x
  exact actual_scaled_cut_integral _ (Pos x) (f x)

theorem cut_energy_param (g:E  →  ℝ)(G:Continuous g)(Pos:∀x,0<g x)(f:E  →  ℝ  →  ℂ)
    (H:Continuous (fun q:E × ℝ => f q.1 (2*g q.1*q.2))):
    Continuous (fun x => energy (g x) (f x)):=
  cut_integral_param g G Pos (fun x t => normSq (f x t)) (Complex.continuous_normSq.comp H)

theorem cut_overlap_param (g:E  →  ℝ)(G:Continuous g)(Pos:∀x,0<g x)(b f:E  →  ℝ  →  ℂ)
    (B:Continuous (fun q:E × ℝ => b q.1 (2*g q.1*q.2)))
    (H:Continuous (fun q:E × ℝ => f q.1 (2*g q.1*q.2))):
    Continuous (fun x => overlap (g x) (b x) (f x)):=
  cut_integral_param g G Pos (fun x t => conj (b x t)*f x t)
    ((Complex.continuous_conj.comp B).mul H)

#print axioms actual_scaled_cut_integral
#print axioms cut_integral_param
end AdS5CFT4.Perturbative.QSC.Gluing

