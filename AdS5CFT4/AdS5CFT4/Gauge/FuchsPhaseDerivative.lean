import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! Actual complex Frobenius phase on a positive real radial
coordinate. All integer weight singularities and the complex
power are differentiated as actual real-radial functions. -/
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Complex
def frobPhase(ν:ℂ)(x:ℝ):ℂ:=Complex.exp (ν*(Real.log x:ℂ))
theorem frob_phase_d(ν:ℂ){x:ℝ}(xp:0<x):
    HasDerivAt (frobPhase ν) (ν*frobPhase ν x/(x:ℂ)) x:=by
  have D:=((Real.hasDerivAt_log xp.ne').ofReal_comp.const_mul ν).cexp
  apply D.congr_deriv
  unfold frobPhase
  push_cast
  ring
theorem frob_phase_ne(ν:ℂ)(x:ℝ):frobPhase ν x≠0:=Complex.exp_ne_zero _
theorem frob_weight_d(ν:ℂ)(w:ℤ){x:ℝ}(xp:0<x):
    HasDerivAt (fun t:ℝ=>frobPhase ν t*(t:ℂ)^w)
      (frobPhase ν x*(x:ℂ)^(w-1)*(ν+(w:ℂ))) x:=by
  have xn:((x:ℂ))≠0:=ofReal_ne_zero.mpr xp.ne'
  have D:HasDerivAt (fun t:ℝ=>(t:ℂ)^w) ((w:ℂ)*(x:ℂ)^(w-1)) x:=
    (hasDerivAt_zpow w (x:ℂ) (Or.inl xn)).comp_ofReal
  apply ((frob_phase_d ν xp).mul D).congr_deriv
  have Z:(x:ℂ)^w=(x:ℂ)^(w-1)*(x:ℂ):=by
    calc (x:ℂ)^w = (x:ℂ)^(w-1+1) := by rw [sub_add_cancel]
      _ = _ := by rw [zpow_add₀ xn,zpow_one]
  rw [Z]
  field_simp [xn] <;>ring
theorem frob_weight_field(ν:ℂ)(w:ℤ){x:ℝ}(xp:0<x){f:ℝ→ℂ}{g:ℂ}(D:HasDerivAt f g x):
    HasDerivAt (fun t:ℝ=>frobPhase ν t*(t:ℂ)^w*f t)
      (frobPhase ν x*(x:ℂ)^(w-1)*((ν+(w:ℂ))*f x+(x:ℂ)*g)) x:=by
  have xn:((x:ℂ))≠0:=ofReal_ne_zero.mpr xp.ne'
  have Z:(x:ℂ)^w=(x:ℂ)^(w-1)*(x:ℂ):=by
    calc (x:ℂ)^w = (x:ℂ)^(w-1+1) := by rw [sub_add_cancel]
      _ = _ := by rw [zpow_add₀ xn,zpow_one]
  apply ((frob_weight_d ν w xp).mul D).congr_deriv
  rw [Z]
  ring
#print axioms frob_weight_field
end AdS5CFT4.Gauge.FuchsTaylor
