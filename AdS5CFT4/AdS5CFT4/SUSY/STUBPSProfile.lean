import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Static, spherical Lorentzian gauged STU BPS branch,
Behrndt–Chamseddine–Sabra hep-th/9807187v3 Eqs.4–7,
with V_I=1/3 and coupling g=L⁻¹. Not the planar thermal branch
or the analytically continued hyperbolic Rényi bolt. The m=0
spherical charged solution is not a regular-horizon black hole.
Here use the genuine harmonic functions and compute their
scalar/gauge derivatives; no Einstein or KSE follows just from
assigning the name BPS. -/
noncomputable section
namespace AdS5CFT4.SUSY.STUBPS
open Real
open scoped BigOperators
abbrev Charges:=Fin 3→ℝ
def h (Q:Charges)(r:ℝ)(i:Fin 3):ℝ:=1+Q i/r^2
def hd (Q:Charges)(r:ℝ)(i:Fin 3):ℝ:= -2*Q i/r^3
def U (Q:Charges)(r:ℝ):ℝ:=(log (h Q r 0)+log (h Q r 1)+log (h Q r 2))/6
def Ud (Q:Charges)(r:ℝ):ℝ:=(hd Q r 0/h Q r 0+hd Q r 1/h Q r 1+hd Q r 2/h Q r 2)/6
def volumeV (Q:Charges)(r:ℝ):ℝ:=exp (3*U Q r)
def ell (Q:Charges)(r:ℝ)(i:Fin 3):ℝ:=2*U Q r-log (h Q r i)
def elld (Q:Charges)(r:ℝ)(i:Fin 3):ℝ:=2*Ud Q r-hd Q r i/h Q r i
def X (Q:Charges)(r:ℝ)(i:Fin 3):ℝ:=exp (ell Q r i)
def At (Q:Charges)(r:ℝ)(i:Fin 3):ℝ:=1/h Q r i
def Atd (Q:Charges)(r:ℝ)(i:Fin 3):ℝ:= -(hd Q r i)/(h Q r i)^2
def k (Q:Charges)(g r:ℝ):ℝ:=g*r*volumeV Q r
def f (Q:Charges)(g r:ℝ):ℝ:=sqrt (1+(k Q g r)^2)
lemma hp (Q:Charges)(qp:∀i,0≤Q i)(r:ℝ)(i:Fin 3):0<h Q r i:=by
 unfold h;exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (qp i) (sq_nonneg r))
lemma vp (Q:Charges)(r:ℝ):0<volumeV Q r:=exp_pos _
lemma xp (Q:Charges)(r:ℝ)(i:Fin 3):0<X Q r i:=exp_pos _
lemma kp {Q:Charges}{g r:ℝ}(gp:0<g)(rp:0<r):0<k Q g r:=by unfold k;exact mul_pos (mul_pos gp rp) (vp Q r)
lemma fp (Q:Charges)(g r:ℝ):0<f Q g r:=sqrt_pos.mpr (by positivity)
lemma fsq (Q:Charges)(g r:ℝ):(f Q g r)^2=1+(k Q g r)^2:=sq_sqrt (by positivity)

theorem h_jet {Q:Charges}{r:ℝ}(rp:0<r)(i:Fin 3):
 HasDerivAt (fun r=>h Q r i) (hd Q r i) r:=by
 unfold h hd
 have H:=((hasDerivAt_const r (Q i)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ rp.ne')).const_add 1
 apply H.congr_deriv
 simp only [Pi.pow_apply,id_eq]
 field_simp [rp.ne'];ring
theorem U_jet {Q:Charges}{r:ℝ}(qp:∀i,0≤Q i)(rp:0<r):
 HasDerivAt (U Q) (Ud Q r) r:=by
 have H0:HasDerivAt (fun r=>log (h Q r 0)) (hd Q r 0/h Q r 0) r:=
  (h_jet rp 0).log (hp Q qp r 0).ne'
 have H1:HasDerivAt (fun r=>log (h Q r 1)) (hd Q r 1/h Q r 1) r:=
  (h_jet rp 1).log (hp Q qp r 1).ne'
 have H2:HasDerivAt (fun r=>log (h Q r 2)) (hd Q r 2/h Q r 2) r:=
  (h_jet rp 2).log (hp Q qp r 2).ne'
 exact ((H0.add H1).add H2).div_const 6
theorem volume_jet {Q:Charges}{r:ℝ}(qp:∀i,0≤Q i)(rp:0<r):
 HasDerivAt (volumeV Q) (3*Ud Q r*volumeV Q r) r:=by
 have H:=((U_jet qp rp).const_mul 3).exp
 change HasDerivAt (fun x:ℝ=>exp (3*U Q x)) (3*Ud Q r*exp (3*U Q r)) r
 rw [mul_comm (3*Ud Q r)]
 exact H
theorem volume_product (Q:Charges)(qp:∀i,0≤Q i)(r:ℝ):
 (volumeV Q r)^2=h Q r 0*h Q r 1*h Q r 2:=by
 unfold volumeV U
 rw [←exp_nat_mul]
 have E: (2:ℝ)*(3*((log (h Q r 0)+log (h Q r 1)+log (h Q r 2))/6))=
  log (h Q r 0)+log (h Q r 1)+log (h Q r 2):=by ring
 rw [Nat.cast_ofNat,E,exp_add,exp_add,exp_log (hp Q qp r 0),
   exp_log (hp Q qp r 1),exp_log (hp Q qp r 2)]

theorem ell_jet {Q:Charges}{r:ℝ}(qp:∀i,0≤Q i)(rp:0<r)(i:Fin 3):
 HasDerivAt (fun r=>ell Q r i) (elld Q r i) r:=
 ((U_jet qp rp).const_mul 2).sub ((h_jet rp i).log (hp Q qp r i).ne')
theorem X_jet {Q:Charges}{r:ℝ}(qp:∀i,0≤Q i)(rp:0<r)(i:Fin 3):
 HasDerivAt (fun r=>X Q r i) (X Q r i*elld Q r i) r:=
 (ell_jet qp rp i).exp
theorem X_eq (Q:Charges)(qp:∀i,0≤Q i)(r:ℝ)(i:Fin 3):
 X Q r i=exp (2*U Q r)/h Q r i:=by rw [X,ell,exp_sub,exp_log (hp Q qp r i)]
theorem ell_trace (Q:Charges)(r:ℝ):∑i:Fin 3,ell Q r i=0:=by
 simp [ell,U,Fin.sum_univ_three];ring
theorem X_product (Q:Charges)(r:ℝ):X Q r 0*X Q r 1*X Q r 2=1:=by
 unfold X
 rw [←exp_add,←exp_add,show ell Q r 0+ell Q r 1+ell Q r 2=0 by
    have H:=ell_trace Q r;simpa [Fin.sum_univ_three,add_assoc] using H,exp_zero]

theorem At_jet {Q:Charges}{r:ℝ}(qp:∀i,0≤Q i)(rp:0<r)(i:Fin 3):
 HasDerivAt (fun r=>At Q r i) (Atd Q r i) r:=by
 unfold At Atd
 apply ((hasDerivAt_const r (1:ℝ)).div (h_jet rp i) (hp Q qp r i).ne').congr_deriv
 ring
theorem At_eq (Q:Charges)(qp:∀i,0≤Q i)(r:ℝ)(i:Fin 3):At Q r i=exp (-2*U Q r)*X Q r i:=by
 rw [X_eq Q qp r i,←mul_div_assoc,←exp_add,show -2*U Q r+2*U Q r=0 by ring,exp_zero]
 rfl

/-- Physical ordered orthonormal frame: e⁰=e^{-2U}f dt,
e¹=e^U/f dr, so the original F_{tr}=−A_t' yields this component. -/
def electricFrame (Q:Charges)(r:ℝ)(i:Fin 3):ℝ:= -exp (U Q r)*Atd Q r i
theorem electric_read (Q:Charges)(qp:∀i,0≤Q i)(r:ℝ)(i:Fin 3):
 electricFrame Q r i/X Q r i= -exp (-U Q r)*(elld Q r i-2*Ud Q r):=by
 unfold electricFrame Atd elld
 rw [X_eq Q qp r i,show exp (2*U Q r)=exp (U Q r)*exp (U Q r) by
  rw [←exp_add];congr 1;ring,exp_neg]
 field_simp [(exp_pos (U Q r)).ne',(hp Q qp r i).ne']
 ring

lemma harmonic_read (Q:Charges)(qp:∀i,0≤Q i){r:ℝ}(rp:0<r)(i:Fin 3):
 hd Q r i/h Q r i= -2/r+2/(r*h Q r i):=by
 unfold hd
 field_simp [rp.ne',(hp Q qp r i).ne']
 unfold h
 field_simp [rp.ne']
 ring

theorem k_jet {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(rp:0<r):
 HasDerivAt (k Q g) (k Q g r*(1/r+3*Ud Q r)) r:=by
 have H:=((hasDerivAt_id' r).const_mul g).mul (volume_jet qp rp)
 apply H.congr_deriv
 unfold k
 field_simp [rp.ne'] <;>ring
end AdS5CFT4.SUSY.STUBPS
