import AdS5CFT4.SUSY.StringPoleNormalization
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! # Condensation of the actual AdS digamma pole tower
On the Euclidean ray s=−2R x, x>0, subtracting the local logarithmic
scale log R leaves log x.  This is a true continuum limit in real R,
not the substitution of Stirling's series or a fit to integer samples.
The only input for the estimate is Bohr–Mollerup convexity of log Γ. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.StringFlat
open Hahn

def g := Real.log ∘ Real.Gamma

theorem gd {x:ℝ}(h:0<x):DifferentiableAt ℝ g x:=by
  exact (Real.differentiableAt_Gamma (fun n↦ne_of_gt (by linarith))).log
    (Real.Gamma_pos_of_pos h).ne'

theorem step {x:ℝ}(h:0<x):g (x+1)=g x+Real.log x:=by
  simp only [g,Function.comp_apply,Real.Gamma_add_one h.ne',
    Real.log_mul h.ne' (Real.Gamma_pos_of_pos h).ne',add_comm]

theorem squeeze {x:ℝ}(h:0<x):Real.log x≤deriv g (x+1) ∧
    deriv g (x+1)≤Real.log (x+1):=by
  have hc:ConvexOn ℝ (Ioi 0) g:=Real.convexOn_log_Gamma
  constructor
  · refine (le_of_eq ?_).trans (hc.slope_le_deriv h (show 0<x+1 by linarith) (by linarith) (gd (by linarith)))
    rw [slope_def_field,show x+1-x=1 by ring,div_one,step h,add_sub_cancel_left]
  · let y:ℝ:=x+1
    have Y:0<y:=by dsimp [y];linarith
    change deriv g y≤Real.log y
    have B:=hc.deriv_le_slope (x:=y) (y:=y+1) Y (show 0<y+1 by linarith)
      (show y<y+1 by linarith) (gd Y)
    rw [slope_def_field,show y+1-y=1 by ring,div_one,step Y,add_sub_cancel_left] at B
    exact B

theorem real_digamma {x:ℝ}(h:0<x):
    Complex.digamma (x:ℂ)=((deriv g x:ℝ):ℂ):=by
  have H:= (gamma_diff (z:=(x:ℂ)) h).hasDerivAt.comp_ofReal
  have R:=Real.differentiableAt_Gamma (s:=x) (fun n↦ne_of_gt (by linarith))
  have E:deriv Complex.Gamma (x:ℂ)=((deriv Real.Gamma x:ℝ):ℂ):=by
    apply H.unique;simpa only [Complex.Gamma_ofReal] using R.hasDerivAt.ofReal_comp
  change deriv Complex.Gamma (x:ℂ)/Complex.Gamma (x:ℂ)=_
  rw [E,Complex.Gamma_ofReal]
  rw [show deriv g x=deriv Real.Gamma x/Real.Gamma x by
    exact (R.hasDerivAt.log (Real.Gamma_pos_of_pos h).ne').deriv]
  push_cast;rfl

/-- Positive shifts, which include both genuine neighboring secants. -/
theorem positive_shift (x b:ℝ)(h:0<x)(hb:0≤b):
    Tendsto (fun R:ℝ↦Real.log (b+R*x)-Real.log R) atTop (𝓝 (Real.log x)):=by
  have A:Tendsto (fun R:ℝ↦b*R⁻¹+x) atTop (𝓝 x):=by
    simpa using (tendsto_inv_atTop_zero.const_mul b).add_const x
  apply ((Real.continuousAt_log h.ne').tendsto.comp A).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  have E:(b+R*x)/R=b*R⁻¹+x:=by field_simp <;>ring
  simp only [Function.comp_def];rw [←E,Real.log_div (by positivity) hr.ne']

theorem euclidean {x:ℝ}(h:0<x):
    Tendsto (fun R:ℝ↦Complex.digamma ((2+R*x:ℝ):ℂ)-(Real.log R:ℂ)) atTop
      (𝓝 (Real.log x:ℂ)):=by
  have B:∀ᶠ R:ℝ in atTop,Real.log (1+R*x)-Real.log R≤deriv g (2+R*x)-Real.log R ∧
      deriv g (2+R*x)-Real.log R≤Real.log (2+R*x)-Real.log R:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    have T:=squeeze (x:=1+R*x) (by positivity)
    rw [show 1+R*x+1=2+R*x by ring] at T
    exact ⟨sub_le_sub_right T.1 _,sub_le_sub_right T.2 _⟩
  have L:=tendsto_of_tendsto_of_tendsto_of_le_of_le' (positive_shift x 1 h (by norm_num))
    (positive_shift x 2 h (by norm_num)) (B.mono (fun _ k↦k.1)) (B.mono (fun _ k↦k.2))
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp L).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  simp only [Function.comp_def,Complex.ofReal_sub,real_digamma (show 0<2+R*x by positivity)]

#print axioms euclidean
end AdS5CFT4.SUSY.StringFlat
