import AdS5CFT4.Gauge.CCLPTwoAreaPoly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
/-! Actual original nonextremal two-independent-spin angular measure.
No BPS assumption in the horizon determinant. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real Matrix MeasureTheory Set
open AdS5CFT4.Gauge.CCLP (gcomp rho dTheta angularDet actual_theta_block tangent_symmetric actual_angular_components)
open AdS5CFT4.SUSY.IndexHorizon
open scoped Interval

def induced(c d qv mv x s:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>gcomp c d mv qv x s i.succ j.succ
theorem measured_det(c d qv mv x s:ℝ):
    (induced c d qv mv x s).det=rho c d x s/dTheta c d s*angularDet c d mv qv x s:=by
  rw [Matrix.det_fin_three]
  have H:=actual_theta_block (a:=c) (b:=d) (m:=mv) (q:=qv) (x:=x) (s:=s)
  have C:∀i j,gcomp c d mv qv x s i j=gcomp c d mv qv x s j i:=by
    intro i j
    exact tangent_symmetric _ _ _ _ _ _ _ _
  unfold induced
  norm_num
  rw [H.1,H.2 2 (by decide),H.2 3 (by decide),C 2 1,H.2 2 (by decide),C 3 1,H.2 3 (by decide),C 3 2]
  unfold angularDet
  ring

theorem physical_horizon_det {c d qv mv x s:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(sp:0<s)(su:s<1)(hor:radial c d qv mv x=0):
    (induced c d qv mv x s).det=s*(1-s)*(areaN c d qv x)^2/(x*(X c)^2*(X d)^2):=by
  have C:=Xpos cp cu
  have D:=Xpos dp du
  have R:=AdS5CFT4.Gauge.CCLP.rho_pos (a:=c) (b:=d) xp sp.le su.le
  have Δ:=AdS5CFT4.Gauge.CCLP.dtheta_pos C D sp.le su.le
  obtain ⟨A,B,M⟩:=actual_angular_components (m:=mv) (q:=qv) C.ne' D.ne' R.ne'
  rw [measured_det,angularDet,A,B,M]
  have E:rho c d x s/dTheta c d s*
       (s*AdS5CFT4.Gauge.CCLP.angularA c d mv qv x s/(X c^2*(rho c d x s)^2)*
        ((1-s)*AdS5CFT4.Gauge.CCLP.angularB c d mv qv x s/(X d^2*(rho c d x s)^2))-
        (s*(1-s)*AdS5CFT4.Gauge.CCLP.angularC c d mv qv x s/(X c*X d*(rho c d x s)^2))^2)=
      s*(1-s)/(X c^2*X d^2*(rho c d x s)^3*dTheta c d s)*
        (AdS5CFT4.Gauge.CCLP.angularA c d mv qv x s*AdS5CFT4.Gauge.CCLP.angularB c d mv qv x s-
          s*(1-s)*(AdS5CFT4.Gauge.CCLP.angularC c d mv qv x s)^2):=by
    field_simp [C.ne',D.ne',R.ne',Δ.ne']
  change _=_
  rw [E,original_horizon_angular_identity xp hor]
  field_simp [C.ne',D.ne',R.ne',Δ.ne',xp.ne']

def entropy(G c d qv x:ℝ):ℝ:=π^2*areaN c d qv x/(2*G*X c*X d*sqrt x)
def actualArea(c d qv mv x:ℝ):ℝ:=(2*π)^2*(∫θ in (0:ℝ)..π/2,sqrt ((induced c d qv mv x ((sin θ)^2)).det))

theorem actual_area_density {c d qv mv x θ:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(qp:0<qv)(hor:radial c d qv mv x=0)(tp:0<θ)(tu:θ<π/2):
    sqrt ((induced c d qv mv x ((sin θ)^2)).det)=
      areaN c d qv x/(X c*X d*sqrt x)*sin θ*cos θ:=by
  have C:=Xpos cp cu
  have D:=Xpos dp du
  have S:0<sin θ:=sin_pos_of_mem_Ioo ⟨tp,by linarith [pi_pos]⟩
  have K:0<cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],tu⟩
  have N:0<areaN c d qv x:=by unfold areaN;positivity
  rw [physical_horizon_det cp cu dp du xp (sq_pos_of_pos S) (by nlinarith [sin_sq_add_cos_sq θ,sq_pos_of_pos K]) hor]
  rw [show 1-(sin θ)^2=(cos θ)^2 by nlinarith [sin_sq_add_cos_sq θ] ]
  rw [show (sin θ)^2*(cos θ)^2*(areaN c d qv x)^2/(x*(X c)^2*(X d)^2)=
    (areaN c d qv x/(X c*X d*sqrt x)*sin θ*cos θ)^2 by
      field_simp [C.ne',D.ne',xp.ne',sqrt_ne_zero'.2 xp];rw [sq_sqrt xp.le],
      sqrt_sq (by positivity)]

theorem actual_entropy {G c d qv mv x:ℝ}(Gp:0<G)(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1)
    (xp:0<x)(qp:0<qv)(hor:radial c d qv mv x=0):
    actualArea c d qv mv x/(4*G)=entropy G c d qv x:=by
  have E:(∫θ in (0:ℝ)..π/2,sqrt ((induced c d qv mv x ((sin θ)^2)).det))=
      ∫θ in (0:ℝ)..π/2, areaN c d qv x/(X c*X d*sqrt x)*(sin θ*cos θ):=by
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
    intro θ h
    dsimp only
    rw [actual_area_density cp cu dp du xp qp hor h.1 h.2]
    ring
  rw [actualArea,E,intervalIntegral.integral_const_mul,AdS5CFT4.Gauge.CCLPFixed.sin_cos_integral,entropy]
  ring

#print axioms physical_horizon_det
#print axioms actual_entropy
end AdS5CFT4.Gauge.CCLPTwoFixed
