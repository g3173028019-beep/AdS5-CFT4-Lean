import AdS5CFT4.Gauge.CCLPAngular
import Mathlib.LinearAlgebra.Matrix.Notation
/-! True intrinsic horizon volume of the literal induced metric.
Use the previously checked SUSY angular integration only after
identifying the actual determinant with its input. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real MeasureTheory
abbrev spatialIx:=Fin 3
def induced(a b s:ℝ):Matrix spatialIx spatialIx ℝ:=fun i j=>
    gcomp a b (mass a b) (charge a b) (h a b) s i.succ j.succ
theorem measured_det(a b s:ℝ):
    (induced a b s).det=horizonVolumeSq a b s:=by
  rw [Matrix.det_fin_three]
  have H:=actual_theta_block (a:=a) (b:=b) (m:=mass a b) (q:=charge a b) (x:=h a b) (s:=s)
  have C:∀i j:Ang,gcomp a b (mass a b) (charge a b) (h a b) s i j=
      gcomp a b (mass a b) (charge a b) (h a b) s j i:=by
    intro i j
    exact tangent_symmetric _ _ _ _ _ _ _ _
  unfold induced
  norm_num
  rw [H.1,H.2 2 (by decide),H.2 3 (by decide),C 2 1,H.2 2 (by decide),C 3 1,H.2 3 (by decide),C 3 2]
  unfold horizonVolumeSq angularDet
  ring
theorem actual_volume_density {a b r θ:ℝ}(al:-1<a)(au:a<1)(bl:-1<b)(bu:b<1)(rr:0<r)(M:r^2=h a b)
    (sp:0<sin θ^2)(su:sin θ^2<1):
    sqrt ((induced a b (sin θ^2)).det)=|AdS5CFT4.SUSY.IndexHorizon.unitQ a b*r*cos θ*sin θ|:=by
  have hp:0<h a b:=M ▸ sq_pos_of_pos rr
  rw [measured_det,original_induced_det al au bl bu hp sp su,←M]
  have H:1-sin θ^2=cos θ^2:=by nlinarith [sin_sq_add_cos_sq θ]
  rw [H]
  have D: (a+b)^2*r^2*sin θ^2*cos θ^2/((1-a)^2*(1-b)^2)=
    (AdS5CFT4.SUSY.IndexHorizon.unitQ a b*r*cos θ*sin θ)^2:=by
      unfold AdS5CFT4.SUSY.IndexHorizon.unitQ
      field_simp [show 1-a≠0 by linarith,show 1-b≠0 by linarith] <;>ring
  rw [D,sqrt_sq_eq_abs]
def actualArea(a b:ℝ):ℝ:=(2*π)^2*(∫θ in (0:ℝ)..π/2,sqrt ((induced a b (sin θ^2)).det))
theorem actual_area_from_metric {a b r:ℝ}(ha:0<a)(hb:0<b)(au:a<1)(bu:b<1)(rr:0<r)(M:r^2=h a b):
    actualArea a b=2*π^2*AdS5CFT4.SUSY.IndexHorizon.unitQ a b*r:=by
  unfold actualArea
  rw [←AdS5CFT4.SUSY.IndexHorizon.angular ha hb au bu rr]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro θ H
  have SN:0<sin θ:=sin_pos_of_mem_Ioo ⟨H.1,by linarith [H.2,pi_pos]⟩
  have CN:0<cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [H.1,pi_pos],H.2⟩
  exact actual_volume_density (by linarith) au (by linarith) bu rr M (sq_pos_of_pos SN) (by nlinarith [sin_sq_add_cos_sq θ,sq_pos_of_pos CN])
#print axioms measured_det
#print axioms actual_area_from_metric
end AdS5CFT4.Gauge.CCLP
