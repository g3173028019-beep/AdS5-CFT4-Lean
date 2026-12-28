import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! True complex powers on the principal branch at a large
positive real rapidity. A fixed finite complex shift has
the first normalized coefficient s*h, from the actual
derivative of cpow at base 1. This is needed instead of
differentiating an uncontrolled leading QSC asymptotic. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def powerFactor(s h:ℂ)(t:ℝ):ℂ:=(1+h*(t:ℂ)⁻¹)^s

theorem powerFactor_identity(s h:ℂ){t:ℝ}(T:0<t):
    ((t:ℂ)+h)^s=(t:ℂ)^s*powerFactor s h t:=by
  have N:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr T.ne'
  have A:(t:ℂ)*(1+h*(t:ℂ)⁻¹)=(t:ℂ)+h:=by field_simp [N]
  unfold powerFactor
  rw [←A,Complex.ofReal_mul_cpow T.le]

theorem shifted_power_hasDeriv(s h:ℂ):
    HasDerivAt (fun z:ℂ=>(1+h*z)^s) (s*h) 0:=by
  have A:HasDerivAt (fun z:ℂ=>1+h*z) h 0:=by
    simpa using (((hasDerivAt_id (0:ℂ)).const_mul h).const_add 1)
  have B:(1+h*(0:ℂ))∈slitPlane:=by simp
  simpa using (A.cpow_const (c:=s) B)

theorem powerFactor_limit(s h:ℂ):Tendsto (powerFactor s h) atTop (𝓝 1):=by
  have D:= (shifted_power_hasDeriv s h).continuousAt
  have E:Tendsto (fun t:ℝ=>(t:ℂ)⁻¹) atTop (𝓝 (0:ℂ)):=by
    simpa only [Complex.ofReal_inv,Complex.ofReal_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).ofReal
  unfold powerFactor
  simpa [Function.comp_def] using D.tendsto.comp E

theorem powerFactor_jet(s h:ℂ):
    Tendsto (fun t:ℝ=>(t:ℂ)*(powerFactor s h t-1)) atTop (𝓝 (s*h)):=by
  have A:HasDerivAt (fun t:ℝ=>(1+h*(t:ℂ))^s) (s*h) 0:=
    (shifted_power_hasDeriv s h).comp_ofReal
  have H:=A.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  unfold powerFactor
  simpa [Function.comp_def,Complex.real_smul] using H

#print axioms powerFactor_identity
#print axioms powerFactor_jet
end AdS5CFT4.Perturbative.QSC.MixedQ
