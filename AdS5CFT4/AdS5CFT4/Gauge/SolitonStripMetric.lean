import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! Selected static AdS5 spatial soliton strip wrapping the contractible
circle and one transverse Cartesian direction, in units L=r0=1.
The original neutral soliton metric and the no-cone circle period were
checked in Moduli.SpatialCircleCigar. The RT prescription compares actual
codimension-two candidate areas, not an assumed global minimizer. -/
noncomputable section
namespace AdS5CFT4.Gauge.SolitonStrip
open Real Matrix
def lapse(r:ℝ):ℝ:=r^2-1/r^2
def H(r:ℝ):ℝ:=r^6-r^2
def induced(r v:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=diagonal ![1/lapse r+r^2*v^2,r^2,lapse r]
def areaDensity(r v:ℝ):ℝ:=sqrt (r^2+H r*v^2)
def P(a:ℝ):ℝ:=sqrt (H a)
def shape(a r:ℝ):ℝ:=P a*r/(sqrt (H r)*sqrt (H r-H a))
theorem Hpos {r:ℝ}(hr:1<r):0<H r:=by
  have A:0<r^2-1:=by nlinarith
  have B:0<r^2+1:=by positivity
  unfold H
  nlinarith [mul_pos (sq_pos_of_pos (by linarith:0<r)) (mul_pos A B)]
theorem Hdiffpos{a r:ℝ}(ha:1<a)(hr:a<r):0<H r-H a:=by
  have A:0<r^2-a^2:=by nlinarith
  have B:0<r^4+r^2*a^2+a^4-1:=by
    have C:1<r^2:=by nlinarith
    nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg r) (sq_nonneg a), sq_nonneg (r^2-1)]
  unfold H
  nlinarith [mul_pos A B]
theorem lapse_pos {r:ℝ}(hr:1<r):0<lapse r:=by
  have A:H r=r^4*lapse r:=by unfold H lapse;field_simp [show r≠0 by linarith] <;>ring
  have B:=Hpos hr
  rw [A] at B
  exact (mul_pos_iff.mp B).resolve_right (by rintro ⟨h,_⟩;exact (pow_nonneg (by linarith:0≤r) 4).not_gt h) |>.2
theorem actual_area_measure {r v:ℝ}(hr:1<r):sqrt (induced r v).det=areaDensity r v:=by
  unfold induced areaDensity
  rw [det_diagonal]
  norm_num [Fin.prod_univ_three]
  congr 1
  have h:=lapse_pos hr
  have X:r^4*lapse r=H r:=by unfold H lapse;field_simp [show r≠0 by linarith] <;>ring
  rw [←X]
  field_simp [h.ne'] <;>ring
theorem actual_on_shell_area {a r:ℝ}(ha:1<a)(hr:a<r):
    areaDensity r (shape a r)=r*sqrt (H r)/sqrt (H r-H a):=by
  have h:=Hpos (ha.trans hr);have d:=Hdiffpos ha hr;have m:=Hpos ha
  have Q:sqrt (H r)>0:=sqrt_pos.mpr h
  have D:sqrt (H r-H a)>0:=sqrt_pos.mpr d
  have A:(r*sqrt (H r)/sqrt (H r-H a))^2=r^2+H r*(shape a r)^2:=by
    unfold shape P
    field_simp [Q.ne',D.ne']
    rw [sq_sqrt h.le,sq_sqrt d.le,sq_sqrt m.le]
    ring_nf
    rw [show sqrt (H r)^4=(sqrt (H r)^2)^2 by ring,sq_sqrt h.le]
  have rp:0<r:=by linarith
  unfold areaDensity
  rw [←A,sqrt_sq (by positivity)]
theorem actual_cyclic_momentum {a r:ℝ}(ha:1<a)(hr:a<r):
    HasDerivAt (areaDensity r) (P a) (shape a r):=by
  have h:=Hpos (ha.trans hr);have d:=Hdiffpos ha hr
  have rp:0<r:=by linarith
  have A:0<r^2+H r*(shape a r)^2:=by positivity
  have V:=hasDerivAt_id' (shape a r)
  have J:=(((V.pow 2).const_mul (H r)).const_add (r^2)).sqrt A.ne'
  apply J.congr_deriv
  norm_num [Pi.pow_apply]
  change H r*(2*shape a r)/(2*areaDensity r (shape a r))=P a
  rw [actual_on_shell_area ha hr]
  unfold shape P
  field_simp [(sqrt_pos.mpr h).ne',(sqrt_pos.mpr d).ne',show r≠0 by linarith]
  rw [sq_sqrt h.le]
  ring
theorem cap_ended_area {r:ℝ}(hr:1<r):areaDensity r 0=r:=by
  simp [areaDensity,sqrt_sq (show 0≤r by linarith)]
#print axioms actual_area_measure
#print axioms actual_on_shell_area
#print axioms actual_cyclic_momentum
#print axioms cap_ended_area
end AdS5CFT4.Gauge.SolitonStrip
