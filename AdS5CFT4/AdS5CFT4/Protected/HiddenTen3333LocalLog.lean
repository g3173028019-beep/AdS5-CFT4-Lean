import AdS5CFT4.Protected.HiddenTen3333SpinZero
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The two previously measured double-pole outer Γ kernels
produce opposite genuine simple-pole logarithmic pieces on
subtracting the character at U=1. This is a local punctured
complex limit, not a global inverse-Mellin contour assertion. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeRow
open Complex Filter Set
open scoped Topology

def logCharacter(L w:ℂ):ℂ:=(exp (-L*w)-1)/w

theorem actual_character(L:ℂ):
 Tendsto (logCharacter L) (𝓝[≠] 0) (𝓝 (-L)):=by
 have H:HasDerivAt (fun w:ℂ=>exp (-L*w)) (-L) 0:=by
  simpa using (((hasDerivAt_id (0:ℂ)).const_mul (-L)).cexp)
 have J:=H.tendsto_slope
 apply J.congr'
 filter_upwards with w
 unfold slope logCharacter
 simp
 ring

theorem measured_same_log(L:ℂ):
 Tendsto (fun w:ℂ=>w^2*Gamma w^2*logCharacter L w) (𝓝[≠] 0) (𝓝 (-L)):=by
 simpa using same_double_pole.mul (actual_character L)

theorem measured_mixed_log(L:ℂ):
 Tendsto (fun w:ℂ=>w^2*Gamma (w-1)*Gamma w*logCharacter L w) (𝓝[≠] 0) (𝓝 L):=by
 simpa using mixed_double_pole.mul (actual_character L)

#print axioms measured_same_log
#print axioms measured_mixed_log
end AdS5CFT4.Protected.HiddenTen.ThreeRow
