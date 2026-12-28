import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Selected spherical one-electric-charge STU family, with curvature k=1.
Unlike the planar three-charge states, the charge parameter obeys
a²=q(m+q). The conventional five-dimensional canonical truncation
and its spherical solution ansatz are physical input; exterior and
horizon identities below are computed on these actual functions.
Radii and L retain physical units. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real Filter Set
open scoped Topology

def H(q r:ℝ):ℝ:=1+q/r^2
def R(q r:ℝ):ℝ:=exp (log (H q r)/6)
def f(L m q r:ℝ):ℝ:=1-m/r^2+(r^2+q)/L^2
def mAt(L q h:ℝ):ℝ:=h^2*(1+(h^2+q)/L^2)
def aAt(L q h:ℝ):ℝ:=sqrt (q*(mAt L q h+q))

theorem H_pos{q r:ℝ}(qp:0≤q)(rp:0<r):0<H q r:=by
  unfold H;positivity
theorem R_pos(q r:ℝ):0<R q r:=exp_pos _
theorem R_six{q r:ℝ}(qp:0≤q)(rp:0<r):R q r^6=H q r:=by
  unfold R
  rw [←exp_nat_mul]
  norm_num
  rw [show (6:ℝ)*(log (H q r)/6)=log (H q r) by ring,exp_log (H_pos qp rp)]
theorem R_cube{q r:ℝ}(qp:0≤q)(rp:0<r):R q r^3=sqrt (H q r):=by
  symm
  apply (sqrt_eq_iff_eq_sq (H_pos qp rp).le (pow_nonneg (R_pos q r).le _)).mpr
  rw [←pow_mul,show 3*2=6 by decide,R_six qp rp]
theorem H_jet(q:ℝ){r:ℝ}(rp:0<r):HasDerivAt (H q) (-2*q/r^3) r:=by
  apply (((hasDerivAt_const r q).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 rp.ne')).const_add 1).congr_deriv
  field_simp [rp.ne'] <;>ring

theorem f_jet(L m q:ℝ){r:ℝ}(rp:0<r):HasDerivAt (f L m q) (2*m/r^3+2*r/L^2) r:=by
  apply ((((hasDerivAt_const r m).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 rp.ne')).const_sub 1).add (((hasDerivAt_pow 2 r).add_const q).div_const (L^2))).congr_deriv
  field_simp [rp.ne'] <;>ring

theorem horizon_factor{L h r:ℝ}(Lp:0<L)(hp:0<h)(rp:0<r)(q:ℝ):
  f L (mAt L q h) q r=(1-h^2/r^2)*(1+(r^2+h^2+q)/L^2):=by
  unfold f mAt
  field_simp [Lp.ne',rp.ne'] <;>ring

theorem horizon_zero{L h:ℝ}(Lp:0<L)(hp:0<h)(q:ℝ):f L (mAt L q h) q h=0:=by
  rw [horizon_factor Lp hp hp,div_self (pow_ne_zero 2 hp.ne'),sub_self,zero_mul]

theorem exterior_positive{L h r q:ℝ}(Lp:0<L)(hp:0<h)(hr:h<r)(qp:0≤q):
    0<f L (mAt L q h) q r:=by
  rw [horizon_factor Lp hp (hp.trans hr)]
  apply mul_pos
  · apply sub_pos.mpr
    rw [div_lt_one (pow_pos (hp.trans hr) 2)]
    nlinarith
  · positivity

theorem m_plus_charge{L:ℝ}(Lp:0<L)(q h:ℝ):
    mAt L q h+q=(h^2+q)*(1+h^2/L^2):=by
  unfold mAt
  ring

def timeCoeff(L m q r:ℝ):ℝ:=-f L m q r/R q r^4
def radialCoeff(L m q r:ℝ):ℝ:=R q r^2/f L m q r
def radiusSq(q r:ℝ):ℝ:=R q r^2*r^2
def X(q r:ℝ)(i:Fin 3):ℝ:=if i=0 then 1/R q r^4 else R q r^2
def staticGram(L m q r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  Matrix.diagonal ![timeCoeff L m q r,radialCoeff L m q r,radiusSq q r,radiusSq q r,radiusSq q r]
def efGram(L m q r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  !![timeCoeff L m q r,1/R q r,0,0,0;
      1/R q r,0,0,0,0;
      0,0,radiusSq q r,0,0;
      0,0,0,radiusSq q r,0;
      0,0,0,0,radiusSq q r]

theorem scalar_constraint(q r:ℝ):X q r 0*X q r 1*X q r 2=1:=by
  simp [X]
  field_simp [(R_pos q r).ne'] <;>ring

theorem actual_det{L m q r:ℝ}(F:f L m q r≠0):
    (staticGram L m q r).det= -(R q r^2*r^3)^2:=by
  rw [staticGram,Matrix.det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_succ,
    Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp [timeCoeff,radialCoeff,radiusSq]
  field_simp [F,(R_pos q r).ne'] <;>ring

theorem EF_bolt{L h:ℝ}(Lp:0<L)(hp:0<h)(q:ℝ):
    efGram L (mAt L q h) q h 0 0=0 ∧
    efGram L (mAt L q h) q h 0 1=1/R q h:=by
  simp [efGram,timeCoeff,horizon_zero Lp hp]

#print axioms exterior_positive
#print axioms R_cube
#print axioms actual_det
#print axioms EF_bolt
end AdS5CFT4.Moduli.SphereSTUOne
