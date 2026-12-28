import AdS5CFT4.Gauge.CCLPFixedMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
/-! Actual intrinsic three-dimensional horizon determinant for
NONextremal equal spin. Independently measured angular integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real Matrix MeasureTheory Set
open scoped Interval
def induced(b qv mv x s:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>AdS5CFT4.Gauge.CCLP.gcomp b b mv qv x s i.succ j.succ

def inducedBlock (b qv mv x s:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![D b x,0,0;0,D b x*s+K b qv mv x*s^2,K b qv mv x*s*(1-s);
    0,K b qv mv x*s*(1-s),D b x*(1-s)+K b qv mv x*(1-s)^2]

theorem actual_induced_block {b qv mv x s:ℝ}(Xn:X b≠0)(Rn:R b x≠0):
    induced b qv mv x s=inducedBlock b qv mv x s:=by
  ext i j
  unfold induced AdS5CFT4.Gauge.CCLP.gcomp
  rw [actual_equal_tangent Xn Rn]
  fin_cases i <;> fin_cases j <;>
    norm_num [AdS5CFT4.Gauge.CCLP.unit,inducedBlock] <;>ring

theorem actual_induced_det {b qv mv x s:ℝ}(Xn:X b≠0)(Rn:R b x≠0):
    (induced b qv mv x s).det=s*(1-s)*(D b x)^2*cap b qv mv x:=by
  rw [actual_induced_block Xn Rn,Matrix.det_fin_three]
  norm_num [inducedBlock,cap]
  ring

theorem actual_nonext_angular_density {b qv mv x θ:ℝ}(bp:0<b)(bu:b<1)(qp:0<qv)(xp:0<x)
    (hor:horizonP b qv mv x=0)(θp:0<θ)(θu:θ<π/2):
    sqrt ((induced b qv mv x ((sin θ)^2)).det)=
      areaN b qv x/((X b)^2*sqrt x)*sin θ*cos θ:=by
  have Xn:0<X b:=Xpos bp bu
  have Rn:0<R b x:=by unfold R;positivity
  have Np:0<areaN b qv x:=by unfold areaN; positivity
  have s:0<sin θ:=sin_pos_of_mem_Ioo ⟨θp,by linarith [pi_pos]⟩
  have c:0<cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],θu⟩
  rw [actual_induced_det Xn.ne' Rn.ne',cap_on_horizon Xn.ne' Rn.ne' xp hor]
  have E:(sin θ)^2*(1-(sin θ)^2)*(D b x)^2*
      ((areaN b qv x)^2/(x*(X b)^2*(R b x)^2)) =
        (areaN b qv x/((X b)^2*sqrt x)*sin θ*cos θ)^2:=by
    rw [show 1-(sin θ)^2=(cos θ)^2 by nlinarith [sin_sq_add_cos_sq θ] ]
    unfold D
    field_simp [Xn.ne',Rn.ne',xp.ne',sqrt_ne_zero'.2 xp]
    rw [sq_sqrt xp.le]
  rw [E,sqrt_sq (by positivity)]

def entropy (G b qv x:ℝ):ℝ:=π^2*areaN b qv x/(2*G*(X b)^2*sqrt x)
def actualArea (b qv mv x:ℝ):ℝ:=(2*π)^2*(∫θ in (0:ℝ)..π/2,sqrt ((induced b qv mv x ((sin θ)^2)).det))

theorem sin_cos_integral:(∫θ in (0:ℝ)..π/2,sin θ*cos θ)=1/2:=by
  have D (θ:ℝ):HasDerivAt (fun s:ℝ=>(sin s)^2/2) (sin θ*cos θ) θ:=by
    apply (((hasDerivAt_sin θ).fun_pow 2).div_const 2).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>D θ)
    ((continuous_sin.mul continuous_cos).intervalIntegrable _ _)]
  norm_num

theorem actual_entropy_area {G b qv mv x:ℝ}(Gp:0<G)(bp:0<b)(bu:b<1)(qp:0<qv)(xp:0<x)
    (hor:horizonP b qv mv x=0):
    actualArea b qv mv x/(4*G)=entropy G b qv x:=by
  have E:(∫θ in (0:ℝ)..π/2,sqrt ((induced b qv mv x ((sin θ)^2)).det))=
      ∫θ in (0:ℝ)..π/2, (areaN b qv x/((X b)^2*sqrt x))*(sin θ*cos θ):=by
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
    intro θ h
    dsimp only
    rw [actual_nonext_angular_density bp bu qp xp hor h.1 h.2]
    ring
  rw [actualArea,E,intervalIntegral.integral_const_mul,sin_cos_integral,entropy]
  ring

#print axioms actual_induced_det
#print axioms actual_entropy_area
end AdS5CFT4.Gauge.CCLPFixed
