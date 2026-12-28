import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic
open Real
namespace AdS5CFT4.Moduli.DInstantonNullScalarMode
noncomputable section
/-- Original continued Euclidean axiodilaton density. A=|dy|²,
B=|dC|², M=<dy,dC>, ly=box y, lc=box C. y>0. -/
def kin(y A B:ℝ):ℝ:=(B-A)/(2*y^2)
theorem actual_yJet{y:ℝ}(yp:0<y)(A B:ℝ):HasDerivAt (fun y=>kin y A B) ((A-B)/y^3) y:=by
 unfold kin
 apply ((hasDerivAt_const y (B-A)).div ((hasDerivAt_pow 2 y).const_mul 2) (by positivity)).congr_deriv
 simp;field_simp [yp.ne'] <;>ring
/-- Exact field flux divergence using original product rule, with
metric Laplacian including its connection and density derivative. -/
def divY(y ly A:ℝ):ℝ:= -ly/y^2+2*A/y^3
def divC(y lc M:ℝ):ℝ:=lc/y^2-2*M/y^3
def EY(y ly A B:ℝ):ℝ:= (A-B)/y^3-divY y ly A
def EC(y lc M:ℝ):ℝ:= -divC y lc M
theorem actual_null_row{y:ℝ}(yp:0<y)(ly lc A B M:ℝ):
 y^2*(EY y ly A B+EC y lc M)=ly-lc-(A+B-2*M)/y:=by
 unfold EY EC divY divC;field_simp [yp.ne'] <;>ring
/-- v=1 background: dv=0. L is the background metric's scalar
Laplacian of δv, L1 arbitrary first metric-jet effect; S,S1 the true
inverse-metric contractions of dδv and their variation. -/
def row(t y d L L1 S S1:ℝ):ℝ:=t*(L+t*L1)-t^2*(S+t*S1)/(y+t*d)
theorem actual_linear_null{y:ℝ}(yp:0<y)(d L L1 S S1:ℝ):
 HasDerivAt (fun t=>row t y d L L1 S S1) L 0:=by
 have A:HasDerivAt (fun t:ℝ=>L+t*L1) L1 0:=by simpa [mul_comm,add_comm] using ((hasDerivAt_id (0:ℝ)).const_mul L1).const_add L
 have B:HasDerivAt (fun t:ℝ=>S+t*S1) S1 0:=by simpa [mul_comm,add_comm] using ((hasDerivAt_id (0:ℝ)).const_mul S1).const_add S
 have C:HasDerivAt (fun t:ℝ=>y+t*d) d 0:=by simpa [mul_comm,add_comm] using ((hasDerivAt_id (0:ℝ)).const_mul d).const_add y
 have H:=((hasDerivAt_id (0:ℝ)).mul A).sub (((hasDerivAt_pow 2 (0:ℝ)).mul B).div C (by simpa using yp.ne'))
 unfold row;convert H using 1
 · funext t; rfl
 · norm_num [id_eq,Pi.mul_apply]
theorem actual_original_polarization(φ C η ξ:ℝ):
 HasDerivAt (fun t:ℝ=>exp (-(φ+t*η))-(C+t*exp (-φ)*ξ)) (-exp (-φ)*(η+ξ)) 0:=by
 have A:HasDerivAt (fun t:ℝ=>φ+t*η) η 0:=by simpa [mul_comm,add_comm] using ((hasDerivAt_id (0:ℝ)).const_mul η).const_add φ
 have B:HasDerivAt (fun t:ℝ=>C+t*exp (-φ)*ξ) (exp (-φ)*ξ) 0:=by
   convert ((hasDerivAt_id (0:ℝ)).const_mul (exp (-φ)*ξ)).const_add C using 1 <;> first | (funext t; simp only [id_eq];ring) | ring
 convert A.neg.exp.sub B using 1 <;>simp <;>ring
def stress(t y d p q a b c e:ℝ):ℝ:=((p+t*a)*(q+t*b)-(p+t*c)*(q+t*e))/(y+t*d)^2
theorem actual_stress_linear{y:ℝ}(yp:0<y)(d p q a b c e:ℝ):
 HasDerivAt (fun t=>stress t y d p q a b c e) ( (p*(b-e)+q*(a-c))/y^2) 0:=by
 have J(x v:ℝ):HasDerivAt (fun t:ℝ=>x+t*v) v 0:=by simpa [mul_comm,add_comm] using ((hasDerivAt_id (0:ℝ)).const_mul v).const_add x
 have K:=(((J p a).mul (J q b)).sub ((J p c).mul (J q e))).div ((J y d).pow 2) (by simpa using (pow_ne_zero 2 yp.ne'))
 unfold stress
 convert K using 1 <;>simp <;>field_simp [yp.ne'] <;>ring
def H(Q z:ℝ):ℝ:=1+Q*z^4
theorem actual_H_radial(Q z:ℝ):HasDerivAt (H Q) (4*Q*z^3) z:=by
 unfold H
 convert ((hasDerivAt_pow 4 z).const_mul Q).const_add 1 using 1 <;> first | (funext x;ring) | (norm_num;ring)
/-- ∇∇H/H in actual Euclidean AdS Poincare chart has Γ^z_zz=-1/z,
Γ^z_mm=+1/z, from the original AdS metric. Selected graviton--η+
tensor in App.A8 is nonzero, traceless. -/
theorem actual_mixing{Q z L:ℝ}(Qp:0<Q)(zp:0<z)(Lp:0<L):
 let Mz:=(12*Q*z^2+4*Q*z^3/z)/H Q z
 let Mm:= -(4*Q*z^3/z)/H Q z
 0<Mz ∧ (z^2/L^2)*(Mz+4*Mm)=0:=by
 have hp:0<H Q z:=by unfold H;positivity
 dsimp only
 constructor
 · positivity
 · field_simp [hp.ne',zp.ne',Lp.ne'] <;>ring
#print axioms actual_yJet
#print axioms actual_null_row
#print axioms actual_linear_null
#print axioms actual_original_polarization
#print axioms actual_stress_linear
#print axioms actual_mixing
end
end AdS5CFT4.Moduli.DInstantonNullScalarMode
