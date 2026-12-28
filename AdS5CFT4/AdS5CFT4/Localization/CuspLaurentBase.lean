import AdS5CFT4.Localization.SchurGasSpectrum
/-! Exact character primitives from LatitudeCylinderAngular,
whose mathematical definitions are unchanged. Reuse the original
SchurGas.circle measure and compact contour; avoid importing the
unrelated 39-leaf annular Hermite chain after workspace recovery.
Only these six elementary character/wave facts are required here. -/
noncomputable section
open Complex MeasureTheory
namespace AdS5CFT4.Localization.CuspLaurent
def char(d:ℤ)(x:ℝ):ℂ:=Complex.exp ((d:ℂ)*(2*Real.pi*Complex.I)*(x:ℂ))
theorem char_add(d e:ℤ)(x:ℝ):char (d+e) x=char d x*char e x:=by
  unfold char
  rw [←Complex.exp_add];congr 1;push_cast;ring
theorem char_zero(x:ℝ):char 0 x=1:=by simp [char]
theorem char_norm(d:ℤ)(x:ℝ):‖char d x‖=1:=by
  unfold char
  rw [show ((d:ℂ)*(2*(Real.pi:ℂ)*I)*(x:ℂ))=(((d:ℝ)*2*Real.pi*x:ℝ):ℂ)*I by push_cast;ring]
  exact norm_exp_ofReal_mul_I _
@[fun_prop] theorem char_cont(d:ℤ):Continuous (char d):=by unfold char;fun_prop
def wave(x:ℝ):ℂ:=char 1 x+char (-1) x
@[fun_prop] theorem wave_cont:Continuous wave:=by unfold wave;fun_prop
end AdS5CFT4.Localization.CuspLaurent
