import AdS5CFT4.Localization.WilsonBoundaryDressingContinuity
/-! The source's inside/outside prescription is exponentiated to
avoid any artificial global logarithm on complex rapidity space.
The stated boundary crossing equation follows from the literal
circle-inversion constant and the physical magnon mass shell. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

def W(x:ℂ):ℂ:=x+x⁻¹
def S(g:ℝ)(x:ℂ):ℂ:=sincH (2*π*(g:ℂ)*W x)
def F(g:ℝ)(x:ℂ):ℂ:=Complex.exp (P g x)*(if ‖x‖<1 then S g x else 1)
def sigma(g:ℝ)(xp xm:ℂ):ℂ:=F g xp/F g xm

lemma W_inv(x:ℂ):W x⁻¹=W x:=by unfold W;rw [inv_inv,add_comm]
lemma S_inv(g:ℝ)(x:ℂ):S g x⁻¹=S g x:=by unfold S;rw [W_inv]
lemma exterior(g:ℝ){x:ℂ}(X:1<‖x‖):F g x=Complex.exp (P g x):=by simp [F,not_lt.mpr X.le]
lemma interior(g:ℝ){x:ℂ}(X:‖x‖<1):F g x=Complex.exp (P g x)*S g x:=by simp [F,X]
lemma inv_interior {x:ℂ}(X:1<‖x‖):‖x⁻¹‖<1:=by
  rw [norm_inv,inv_lt_one₀ (zero_lt_one.trans X)]
  exact X
theorem inversion_exp(g:ℝ){x:ℂ}(X:1<‖x‖):
    F g x*F g x⁻¹=Complex.exp (-mean g)*S g x:=by
  have H:x≠0:=by intro E;rw [E,norm_zero] at X;linarith
  rw [exterior g X,interior g (inv_interior X),S_inv,←mul_assoc,←Complex.exp_add,inversion g H X.ne']

lemma sinh_shift(z:ℂ):Complex.sinh (z+2*π*I)=Complex.sinh z:=by
  rw [Complex.sinh,Complex.sinh,Complex.exp_add,
    show -(z+2*π*I)= -z+ -(2*π*I) by ring,Complex.exp_add,
    Complex.exp_two_pi_mul_I,Complex.exp_neg (2*π*I),Complex.exp_two_pi_mul_I,inv_one,mul_one,mul_one]

theorem crossing(g:ℝ){xp xm:ℂ}(G:g≠0)(A:1<‖xp‖)(B:1<‖xm‖)
    (Mp:W xp≠0)(Mm:W xm≠0)
    (mass:(g:ℂ)*(W xp-W xm)=I)
    (N:Complex.sinh (2*π*(g:ℂ)*W xm)≠0):
    sigma g xp xm*sigma g xp⁻¹ xm⁻¹=W xm/W xp:=by
  have GN:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G
  have PI:(π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have U:2*π*(g:ℂ)*W xp=2*π*(g:ℂ)*W xm+2*π*I:=by linear_combination 2*(π:ℂ)*mass
  have Sp:Complex.sinh (2*π*(g:ℂ)*W xp)=Complex.sinh (2*π*(g:ℂ)*W xm):=by rw [U,sinh_shift]
  unfold sigma
  rw [div_mul_div_comm,inversion_exp g A,inversion_exp g B]
  unfold S sincH
  rw [if_neg (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) PI) GN) Mp),if_neg (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) PI) GN) Mm),Sp]
  field_simp [N,GN,PI,Mp,Mm,Complex.exp_ne_zero]
  <;> ring

theorem unitary(g:ℝ){x:ℂ}(X:1<‖x‖):‖sigma g x (conj x)‖=1:=by
  have Y:1<‖conj x‖:=by simpa using X
  unfold sigma
  rw [exterior g X,exterior g Y,←conjugation,norm_div,Complex.norm_exp,Complex.norm_exp,Complex.conj_re]
  exact div_self (Real.exp_ne_zero _)

theorem reverse(g:ℝ){xp xm:ℂ}(A:1<‖xp‖)(B:1<‖xm‖):
    sigma g xp xm*sigma g (-xm) (-xp)=1:=by
  have C:1<‖-xp‖:=by simpa using A
  have D:1<‖-xm‖:=by simpa using B
  unfold sigma
  rw [exterior g A,exterior g B,exterior g C,exterior g D,parity,parity]
  field_simp [Complex.exp_ne_zero]

#print axioms crossing
#print axioms unitary
#print axioms reverse
end AdS5CFT4.Localization.BoundaryDressing
