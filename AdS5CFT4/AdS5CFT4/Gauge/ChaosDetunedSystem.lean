import AdS5CFT4.Gauge.ChaosStarDirections
/-! # Removing the moving apparent sound pole on the resolved parameter chart
Use e=3(w/q)²−2, r=(1+iw)/e, l=e r. A zero of g=e−f may
cross the exterior. The 2×2 system below is *regular there*: no 1/g
enters its matrix. This is not obtained by assuming regularity of a
chosen solution at the moving point. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune
open Complex
open AdS5CFT4.Gauge.BulkSound
def lam (e r:ℂ):=e*r
def tau (e r:ℂ):= -(1-lam e r)^2/(2+e)
def sig (e r:ℂ):=(r*(2-lam e r)-tau e r)/2
def S (e r u:ℂ):=sig e r*u+tau e r/(1+u)
def Sd (e r u:ℂ):=sig e r-tau e r/(1+u)^2
def G (e u:ℂ):=e-f u
def A (e r u:ℂ):=G e u*S e r u-lam e r*u
def B (e u:ℂ):=(G e u)^2
def C (e r u:ℂ):= -(S e r u)^2
def D (e r u:ℂ):=(1+(1-lam e r)*u^2)/u-G e u*S e r u
def Ad (e r u:ℂ):=2*u*S e r u+G e u*Sd e r u-lam e r
def Bd (e u:ℂ):=4*u*G e u
def K (e r u:ℂ):=tau e r*(e*(u^2+u+1)+(u-1)*(2*u+1))/(1+u)
def eqn (e r u Y D DD:ℂ):=u*(G e u)*f u*DD+
  ((-1-3*u^2+2*lam e r*u^2)*G e u-4*u^2*f u)*D+
  (K e r u*G e u-4*lam e r*u^3)*Y
theorem original {c q e r u:ℂ} (E:3*c^2-2=e) (W:1+I*c*q=lam e r)
    (Q:q^2=3*tau e r) (p:1+u≠0) (Y d dd:ℂ):
    regular c q u Y d dd=eqn e r u Y d dd:=by
  have J:I*c*q=lam e r-1:=by linear_combination W
  simp only [regular,eqn,g,n,AdS5CFT4.Gauge.BulkSound.r,K,G,f,show 2*I*c*q=2*(I*c*q) by ring,show 4*I*c*q=4*(I*c*q) by ring,Q,J,←E]
  field_simp [p];ring
/-- Differentiate fY'=AY+BZ, then substitute the second first-order
row. The degenerating coefficient g is *not* assumed nonzero. -/
theorem eliminate {e r u Y Z y z yy:ℂ} (h:u≠0) (p:1+u≠0) (ff:f u≠0)
    (first:f u*y=A e r u*Y+B e u*Z) (second:f u*z=C e r u*Y+D e r u*Z)
    (der:f u*yy-2*u*y=Ad e r u*Y + A e r u*y + Bd e u*Z+B e u*z):
    eqn e r u Y y yy=0:=by
  have L:lam e r*(2-lam e r)=(2*sig e r+tau e r)*e:=by unfold sig lam;ring
  let P:=u*G e u*(2*u+A e r u)+(-1-3*u^2+2*lam e r*u^2)*G e u-4*u^2*f u
  have T:u*G e u*f u*Ad e r u+u*G e u*B e u*C e r u+P*A e r u+f u*(K e r u*G e u-4*lam e r*u^3)=
      u^3*G e u*(lam e r*(2-lam e r)-(2*sig e r+tau e r)*e):=by
    unfold P A B C Ad K S Sd G f;field_simp [p];ring
  rw [L,sub_self,mul_zero] at T
  have H:u*G e u*f u*Bd e u+u*G e u*B e u*D e r u+P*B e u=0:=by
    unfold P A B Bd D G f;field_simp [h];ring
  apply (mul_eq_zero.mp (show f u*eqn e r u Y y yy=0 from ?_)).resolve_left ff
  unfold eqn
  linear_combination (u*G e u*f u)*der + (u*G e u*B e u)*second + P*first + Y*T+Z*H
theorem horizon_matrix (e r:ℂ): A e r 1= -(lam e r)^2/2 ∧ B e 1=e^2 ∧
  C e r 1= -r^2*(2-lam e r)^2/4 ∧ D e r 1=(2-lam e r)^2/2:=by
  refine ⟨?_,?_,?_,?_⟩ <;>norm_num [A,B,C,D,S,sig,G,f,lam] <;>ring
theorem regular_K {q:ℂ} (Q:q^2= -3/2) (r u Y d dd:ℂ):eqn 0 r u Y d dd=(f u)^2*Star.eqn u Y d dd:=by
  by_cases p:1+u=0
  · have U:u= -1:=by linear_combination p
    subst u;norm_num [eqn,G,f,K,lam]
  · have c:=(Star.star_parameters Q)
    have E:3*(I/q)^2-2=0:=by rw [c.1];norm_num
    have F:1+I*(I/q)*q=lam 0 r:=by rw [c.2];simp [lam]
    have Kq:q^2=3*tau 0 r:=by rw [Q];norm_num [tau,lam]
    rw [←original E F Kq p,Star.sound_reduction c.1 Q c.2 p]
#print axioms eliminate
end AdS5CFT4.Gauge.Chaos.Detune
