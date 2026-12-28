import AdS5CFT4.Moduli.D3FullBlackHorizon
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Actual tangential eight-dimensional horizon area per unit
three-volume in the asymptotically normalized D3 coordinates.
The three flat directions and the five round angular directions
have their original different warp factors before determinant.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Matrix MeasureTheory VolumeWarp
open scoped BigOperators
def hawkingT(C h:ℝ):ℝ:=1/(π*h*sqrt (H C h))
def horizonGram(C h:ℝ):Matrix (Fin 8) (Fin 8) ℝ:=
    diagonal (fun i:Fin 8=>if i.val<3 then (sqrt (H C h))⁻¹ else h^2*sqrt (H C h))
def areaDensity(C h:ℝ):ℝ:=sqrt ((horizonGram C h).det)
def horizonArea(C h:ℝ):ℝ:=∫ _:FiveSphere,areaDensity C h ∂sphereMeasure
theorem Hpos {C h:ℝ}(Cp:0<C)(hp:0<h):0<H C h:=by unfold H;positivity
theorem area_det {C h:ℝ}(Cp:0<C)(hp:0<h):
    (horizonGram C h).det=h^10*H C h:=by
  unfold horizonGram
  rw [det_diagonal]
  norm_num [Fin.prod_univ_succ]
  have w:sqrt (H C h)≠0:=(sqrt_pos.mpr (Hpos Cp hp)).ne'
  have w2:=sq_sqrt (Hpos Cp hp).le
  calc _=h^10*sqrt (H C h)^2:=by field_simp [w] <;>ring
    _=_:=by rw [w2]
theorem actual_area_density {C h:ℝ}(Cp:0<C)(hp:0<h):
    areaDensity C h=h^5*sqrt (H C h):=by
  unfold areaDensity
  rw [area_det Cp hp]
  apply (sqrt_eq_iff_eq_sq (by positivity [Hpos Cp hp]) (by positivity [Hpos Cp hp])).mpr
  rw [mul_pow,sq_sqrt (Hpos Cp hp).le]
  ring
theorem actual_horizon_area {C h:ℝ}(Cp:0<C)(hp:0<h):
    horizonArea C h=π^3*h^5*sqrt (H C h):=by
  unfold horizonArea
  rw [actual_area_density Cp hp]
  simp [fiveSphere_area,smul_eq_mul]
  ring
theorem actual_temperature_pos {C h:ℝ}(Cp:0<C)(hp:0<h):0<hawkingT C h:=by
  unfold hawkingT;positivity [Hpos Cp hp,pi_pos]
theorem actual_area_pos {C h:ℝ}(Cp:0<C)(hp:0<h):0<areaDensity C h:=by
  rw [actual_area_density Cp hp]
  positivity [Hpos Cp hp]
theorem temperature_four {C h:ℝ}(Cp:0<C)(hp:0<h):
    (hawkingT C h)^4=h^4/(π^4*(h^4+C)^2):=by
  unfold hawkingT
  rw [div_pow,one_pow,mul_pow,mul_pow,show sqrt (H C h)^4=(sqrt (H C h)^2)^2 by ring,
    sq_sqrt (Hpos Cp hp).le]
  unfold H
  field_simp [hp.ne',pi_pos.ne',show h^4+C≠0 by positivity] <;>ring
theorem area_eight {C h:ℝ}(Cp:0<C)(hp:0<h):
    (areaDensity C h)^8=(h^4)^6*(h^4+C)^4:=by
  rw [actual_area_density Cp hp,mul_pow,show sqrt (H C h)^8=(sqrt (H C h)^2)^4 by ring,
    sq_sqrt (Hpos Cp hp).le]
  unfold H
  field_simp [hp.ne'] <;>ring
#print axioms actual_horizon_area
#print axioms temperature_four
#print axioms area_eight
end AdS5CFT4.Moduli.FullBlackD3
