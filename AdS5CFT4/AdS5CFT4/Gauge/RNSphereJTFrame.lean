import AdS5CFT4.Gauge.KerrHopfFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Genuine Lorentzian 2d conformal metric g2=e^{2A(t,x)}(-dt²+dx²)
and round unit S³ radius R=e^U(t,x), in the original round
Maurer frame dσ_i=-2σ_j∧σ_k. Both base coordinate directions vary;
not a static specialization of the previously checked Hopf sector.
The 2d Lorentz conformal chart is the selected local scope. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNSphereJT
open Real Matrix Finset
open scoped BigOperators
abbrev Ix:=Fin 5
open KerrHopf (wedge)
def scale(T R:ℝ)(i:Ix):ℝ:=if i.val<2 then T else R
def vielbein(T R:ℝ):Matrix Ix Ix ℝ:=diagonal (scale T R)
def invVielbein(T R:ℝ):Matrix Ix Ix ℝ:=diagonal (fun i=>(scale T R i)⁻¹)
def sign(i:Ix):ℝ:=if i=0 then -1 else 1
def metric(T R:ℝ):Matrix Ix Ix ℝ:=(vielbein T R).transpose*diagonal sign*vielbein T R

theorem actual_dual {T R:ℝ}(ht:T≠0)(hr:R≠0):
    vielbein T R*invVielbein T R=1:=by
  rw [vielbein,invVielbein,diagonal_mul_diagonal,←diagonal_one]
  congr 1
  funext i
  unfold scale
  split_ifs <;> simp_all

theorem actual_metric_det(T R:ℝ):(metric T R).det= -(T^2*R^3)^2:=by
  unfold metric vielbein
  rw [det_mul,det_mul,det_transpose,det_diagonal,det_diagonal]
  norm_num [scale,sign,Fin.prod_univ_succ] <;>ring

theorem actual_volume {T R:ℝ}(ht:0<T)(hr:0<R):
    sqrt (-(metric T R).det)=T^2*R^3:=by rw [actual_metric_det,neg_neg,sqrt_sq (by positivity)]

structure Coeff where
  a0:ℝ
  a1:ℝ
  u0:ℝ
  u1:ℝ
  k:ℝ

def dRaw(T R At Ax Ut Ux:ℝ)(k i j:Ix):ℝ:=
  ![T*Ax*wedge 1 0 i j,T*At*wedge 0 1 i j,
    R*Ut*wedge 0 2 i j+R*Ux*wedge 1 2 i j-2*R*wedge 3 4 i j,
    R*Ut*wedge 0 3 i j+R*Ux*wedge 1 3 i j-2*R*wedge 4 2 i j,
    R*Ut*wedge 0 4 i j+R*Ux*wedge 1 4 i j-2*R*wedge 2 3 i j] k

def dFrame(C:Coeff)(k i j:Ix):ℝ:=
  ![C.a1*wedge 1 0 i j,C.a0*wedge 0 1 i j,
    C.u0*wedge 0 2 i j+C.u1*wedge 1 2 i j-2*C.k*wedge 3 4 i j,
    C.u0*wedge 0 3 i j+C.u1*wedge 1 3 i j-2*C.k*wedge 4 2 i j,
    C.u0*wedge 0 4 i j+C.u1*wedge 1 4 i j-2*C.k*wedge 2 3 i j] k
def physicalCoeff(T R At Ax Ut Ux:ℝ):Coeff:=⟨At/T,Ax/T,Ut/T,Ux/T,1/R⟩

theorem actual_exterior_pullback {T R:ℝ}(ht:T≠0)(hr:R≠0)(At Ax Ut Ux:ℝ)(k i j:Ix):
    dRaw T R At Ax Ut Ux k i j/(scale T R i*scale T R j)=
      dFrame (physicalCoeff T R At Ax Ut Ux) k i j:=by
  fin_cases k <;>fin_cases i <;>fin_cases j <;>
    norm_num [dRaw,dFrame,scale,wedge,physicalCoeff,ht,hr] <;>
    try field_simp [ht,hr] <;>ring

theorem physical_exterior_jet {A U:ℝ→ℝ}{t s a u:ℝ}
    (DA:HasDerivAt A a t)(DU:HasDerivAt U u s):
    HasDerivAt (fun t=>exp (A t)) (exp (A t)*a) t ∧
    HasDerivAt (fun s=>exp (U s)) (exp (U s)*u) s:=⟨DA.exp,DU.exp⟩

#print axioms actual_dual
#print axioms actual_metric_det
#print axioms actual_exterior_pullback
end AdS5CFT4.Gauge.RNSphereJT
