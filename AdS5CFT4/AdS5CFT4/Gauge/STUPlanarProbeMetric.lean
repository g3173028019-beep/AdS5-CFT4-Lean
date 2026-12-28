import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
/-! Selected one-charge planar STU probe at μ₁=1 (L=1).
The original IIB uplift metric and electric potential are those
of hep-th/9903214 eqs.(2.1),(2.5),(2.8), with the standard planar
limit. The independently established STU five-dimensional solution
is physics input. The worldvolume is a static co-rotating D3
wrapping the three flat spatial directions, not a spherical giant. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUPlanarProbe
open Real Matrix
def harm(q r:ℝ):ℝ:=1+q/r^2
def mass(q h:ℝ):ℝ:=h^2*(h^2+q)
def f(q h r:ℝ):ℝ:=r^2*harm q r-mass q h/r^2
def root(q r:ℝ):ℝ:=(harm q r)^(1/3:ℝ)
theorem harm_pos {q r:ℝ}(hq:0≤q)(hr:0<r):0<harm q r:=by
  unfold harm;positivity
theorem root_pos {q r:ℝ}(hq:0≤q)(hr:0<r):0<root q r:=by unfold root;positivity [harm_pos hq hr]
theorem root_cube {q r:ℝ}(hq:0≤q)(hr:0<r):root q r^3=harm q r:=by
  unfold root
  rw [←rpow_mul_natCast (harm_pos hq hr).le]
  norm_num
def A(q h r:ℝ):ℝ:=sqrt (mass q h*q)*(1/(h^2+q)-1/(r^2+q))
def μ(q h:ℝ):ℝ:=sqrt (mass q h*q)/(h^2+q)
theorem gauge_horizon(q h:ℝ):A q h h=0:=by unfold A;ring
theorem μsq {q h:ℝ}(hq:0≤q)(hh:0<h):μ q h^2=h^2*q/(h^2+q):=by
  unfold μ
  rw [div_pow,sq_sqrt (by unfold mass;positivity)]
  unfold mass
  field_simp [show h^2+q≠0 by positivity] <;>ring
def X(q r:ℝ)(i:Fin 3):ℝ:=if i=0 then 1/root q r^2 else root q r
def Δ(q r:ℝ)(μ:Fin 3→ℝ):ℝ:=∑i:Fin 3,X q r i*(μ i)^2
def axis(i:Fin 3):ℝ:=if i=0 then 1 else 0
theorem at_axis(q r:ℝ):Δ q r axis=1/root q r^2:=by
  norm_num [Δ,axis,X,Fin.sum_univ_three]
def g5(q h r:ℝ)(i:Fin 5):ℝ:=if i=0 then -f q h r/root q r^2
    else if i=1 then root q r/f q h r else root q r*r^2
def induced(q h r ω:ℝ)(i:Fin 4):ℝ:=
    sqrt (Δ q r axis)*(g5 q h r (if i=0 then 0 else i.succ))+
      if i=0 then axis 0^2*(ω+A q h r)^2/(sqrt (Δ q r axis)*X q r 0) else 0
def E(q h r ω:ℝ):ℝ:=f q h r/harm q r-harm q r*(ω+A q h r)^2
theorem actual_induced {q h r:ℝ}(hq:0≤q)(hr:0<r)(ω:ℝ)(i:Fin 4):
    induced q h r ω i=if i=0 then -E q h r ω else r^2:=by
  have P:=root_pos hq hr
  have R:=root_cube hq hr
  have S:sqrt (Δ q r axis)=1/root q r:=by
    rw [at_axis]
    rw [sqrt_div (by norm_num),sqrt_one,sqrt_sq P.le]
  unfold induced
  rw [S]
  fin_cases i <;>norm_num [axis,X,g5,E,Fin.succ]
  all_goals try rw [←R]
  all_goals field_simp [P.ne'] <;>ring
theorem exterior_pos {q h r:ℝ}(hq:0≤q)(hh:0<h)(hr:h<r):0<f q h r:=by
  have hp:0<r:=hh.trans hr
  have R:r^2-h^2>0:=by nlinarith only [mul_pos (sub_pos.mpr hr) (show 0<r+h by positivity)]
  have E:f q h r=(r^2-h^2)*(r^2+h^2+q)/r^2:=by
    unfold f mass harm;field_simp [hp.ne'] <;>ring
  rw [E];positivity
def grandE(q h r:ℝ):ℝ:=E q h r 0
theorem actual_grand_norm {q h r:ℝ}(hq:0≤q)(hh:0<h)(hr:0<r):
    grandE q h r=(r^2-h^2)*(1+h^4/(r^2*(h^2+q))):=by
  have SQ:sqrt (mass q h*q)^2=mass q h*q:=sq_sqrt (by unfold mass;positivity)
  unfold grandE E A
  rw [zero_add,mul_pow,SQ]
  unfold f harm mass
  field_simp [hh.ne',hr.ne',show h^2+q≠0 by positivity,show r^2+q≠0 by positivity] <;>ring
theorem timelike_exterior {q h r:ℝ}(hq:0≤q)(hh:0<h)(hr:h<r):0<grandE q h r:=by
  have hp:0<r:=hh.trans hr
  have R:r^2-h^2>0:=by nlinarith only [mul_pos (sub_pos.mpr hr) (show 0<r+h by positivity)]
  rw [actual_grand_norm hq hh hp];positivity
theorem measured_area {q h r ω:ℝ}(hq:0≤q)(hr:0<r)(he:0≤E q h r ω):
    sqrt (abs ((diagonal (induced q h r ω):Matrix (Fin 4) (Fin 4) ℝ).det))=
      r^3*sqrt (E q h r ω):=by
  have D:((diagonal (induced q h r ω):Matrix (Fin 4) (Fin 4) ℝ).det)=
      -((r^3)^2*E q h r ω):=by
    rw [det_diagonal]
    simp_rw [actual_induced hq hr ω]
    norm_num [Fin.prod_univ_succ]
    ring
  rw [D,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) he),sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
#print axioms actual_induced
#print axioms actual_grand_norm
#print axioms timelike_exterior
#print axioms measured_area
end AdS5CFT4.Gauge.STUPlanarProbe
