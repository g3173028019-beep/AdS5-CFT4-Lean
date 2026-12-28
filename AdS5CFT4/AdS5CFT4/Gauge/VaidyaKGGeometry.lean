import AdS5CFT4.Gauge.VaidyaMetric
import AdS5CFT4.Gauge.CartanChiralForms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! The original five-dimensional Vaidya geometry in EF coordinates
(v,r,x,y,z). Retain actual inverse, Lorentzian volume and neutral
incoming-shell metric, with no time-stationarity assumption.
These normalize the scalar quadratic action independently of any
assumed quench response or radial jump. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Matrix
open AdS5CFT4.Gauge.CartanChiral (Idx Pnt spaceD)
open AdS5CFT4.Gauge.Vaidya (f fr fv dynamicMetric dynamicInverse)
open AdS5CFT4.Moduli.Black (Ix)
def ix : Idx→Ix:=![.v,.r,.x 0,.x 1,.x 2]
def g (L m r:ℝ):Matrix Idx Idx ℝ:=fun i j=>
  dynamicMetric L (fun _=>m) 0 r (ix i) (ix j)
def gi (L m r:ℝ):Matrix Idx Idx ℝ:=fun i j=>
  dynamicInverse L (fun _=>m) 0 r (ix i) (ix j)
theorem actual_g (L m r:ℝ):
    g L m r=!![-f L m r,1,0,0,0;1,0,0,0,0;0,0,r^2/L^2,0,0;0,0,0,r^2/L^2,0;0,0,0,0,r^2/L^2]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [g,ix,dynamicMetric,AdS5CFT4.Moduli.Black.metric]
theorem actual_gi (L m r:ℝ):
    gi L m r=!![0,1,0,0,0;1,f L m r,0,0,0;0,0,L^2/r^2,0,0;0,0,0,L^2/r^2,0;0,0,0,0,L^2/r^2]:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [gi,ix,dynamicInverse,AdS5CFT4.Moduli.Black.inverse]
theorem actual_inverse {L m r:ℝ}(lp:0<L)(rp:0<r):g L m r*gi L m r=1:=by
  rw [actual_g,actual_gi]
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] <;>
    field_simp [lp.ne',rp.ne'] <;>ring
theorem determinant (L m r:ℝ):(g L m r).det= -(r/L)^6:=by
  let A:=g L m r
  have M:A.submatrix (1:Idx).succAbove Fin.succ=
      Matrix.diagonal (![1,r^2/L^2,r^2/L^2,r^2/L^2]:Fin 4→ℝ):=by
    ext i j
    change g L m r ((1:Idx).succAbove i) (Fin.succ j)=_
    rw [actual_g]
    fin_cases i <;>fin_cases j <;>norm_num [Matrix.diagonal_apply,Fin.succAbove]
  change A.det=_
  rw [Matrix.det_succ_row A 1]
  have row(j:Idx):A 1 j=if j=0 then 1 else 0:=by unfold A;rw [actual_g];fin_cases j <;>norm_num
  simp_rw [row]
  norm_num [Fin.sum_univ_succ]
  rw [M,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  ring
def weight(L r:ℝ):ℝ:=r^3/L^3
theorem actual_volume {L m r:ℝ}(lp:0<L)(rp:0<r):
    sqrt (-(g L m r).det)=weight L r:=by
  rw [determinant,neg_neg,show (r/L)^6=(r^3/L^3)^2 by ring,sqrt_sq (by positivity)]
  rfl
def weightD(L r:ℝ):ℝ:=3*r^2/L^3
theorem weight_jet (L r:ℝ):HasDerivAt (weight L) (weightD L r) r:=by
  unfold weight weightD
  simpa using ((hasDerivAt_pow 3 r).div_const (L^3))
def massTerm(L r k M2:ℝ):ℝ:=M2+L^2/r^2*k^2
#print axioms actual_inverse
#print axioms actual_volume
end AdS5CFT4.Gauge.VaidyaKG
