import AdS5CFT4.Gauge.KIScalarAllPotential
/-! Original charged scalar KI potentials (not charged matter).
From Ishibashi–Kodama arXiv:1103.6148v2 Eqs.(6.21)–(6.25),
n=3,K=0,L=r_h=1. Put massC=2M=1+A, A=Q²,
t=Cδ, d=massC(1+mδ). Their original charge relation is A=4td,
and massC=d−mt. Parameters a,e generalize H_-=m+6du²
and H_+=1−6tu². The KI decoupling is an explicit
physics input. No silent substitution of the neutral potential. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged
open Real Set
abbrev exterior:=KIAll.exterior
structure Parameters where
  m : ℝ
  d : ℝ
  t : ℝ
  hm : 0<m
  hd : 0<d
  ht : 0≤t
  physical : d-m*t=1+4*t*d

def A(P:Parameters):ℝ:=4*P.t*P.d
def massC(P:Parameters):ℝ:=P.d-P.m*P.t
theorem C_eq(P:Parameters):massC P=1+A P:=P.physical
theorem A_nn(P:Parameters):0≤A P:=by unfold A; exact mul_nonneg (mul_nonneg (by norm_num) P.ht) P.hd.le
theorem d_lower(P:Parameters):1+A P≤P.d:=by
  have N:=mul_nonneg P.hm.le P.ht
  unfold A; linarith [P.physical]
def black(P:Parameters)(u:ℝ):ℝ:=1-massC P*u^4+A P*u^6
def blackD(P:Parameters)(u:ℝ):ℝ:= -4*massC P*u^3+6*A P*u^5
theorem black_jet(P:Parameters)(u:ℝ):HasDerivAt (black P) (blackD P u) u:=by
  convert (((hasDerivAt_pow 4 u).const_mul (massC P)).const_sub 1).add
    ((hasDerivAt_pow 6 u).const_mul (A P)) using 1
  · rfl
  · norm_num [blackD];ring
theorem black_factor(P:Parameters)(u:ℝ):black P u=(1-u^2)*(1+u^2-A P*u^4):=by
  unfold black;rw [C_eq];ring
theorem black_pos(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):0<black P u:=by
  obtain ⟨h0,h1⟩:=hu
  have h2:u^2<1:=pow_lt_one₀ h0.le h1 (by norm_num)
  have h4:u^4≤u^2:=by nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h2.le)]
  have N:0≤A P:=A_nn P
  have B:0<1+u^2-A P*u^4:=by
    have E:=mul_nonneg N (sub_nonneg.mpr h4)
    have F:=mul_nonneg (sub_nonneg.mpr hA.le) (sq_nonneg u)
    nlinarith only [h2,E,F]
  rw [black_factor];exact mul_pos (sub_pos.mpr h2) B
def H(a e u:ℝ):ℝ:=a+6*e*u^2
theorem H_jet(a e u:ℝ):HasDerivAt (H a e) (12*e*u) u:=by
  unfold H
  convert (((hasDerivAt_pow 2 u).const_mul (6*e)).const_add a) using 1 <;>ring
def minusPoly(P:Parameters)(u:ℝ):ℝ:=
  (-135*P.d^2*u^4+27*P.m*P.d*u^2+P.m^2/4)*(-1/u^2)-
  756*P.t*P.d^3*u^8-9*(28*P.m*P.t-9*massC P)*P.d^2*u^6+
  P.d*(-P.m^2*P.t+39*P.m*massC P)*u^4+
  (4*P.m^3*P.t+9*P.m^2*massC P/4)*u^2+P.m^3
def plusPoly(P:Parameters)(u:ℝ):ℝ:=
  (-135*P.t^2*u^4-27*P.t*u^2+1/4)*(-1/u^2)-
  756*P.t^3*P.d*u^8+
  9*(28*P.m*P.t+37*massC P)*P.t^2*u^6+
  (-P.m*P.t^2-40*P.t*massC P)*u^4+
  (-4*P.m*P.t-7*massC P/4)*u^2+P.m
def potentialMinus(P:Parameters)(u:ℝ):ℝ:=black P u*minusPoly P u/H P.m P.d u^2
def potentialPlus(P:Parameters)(u:ℝ):ℝ:=black P u*plusPoly P u/H 1 (-P.t) u^2
def g(a e u:ℝ):ℝ:=1/(2*u)-12*e*u/H a e u
def dg(a e u:ℝ):ℝ:= -1/(2*u^2)-12*e/H a e u+144*e^2*u^2/H a e u^2
theorem g_jet {a e u:ℝ}(hu:0<u)(hH:H a e u≠0):HasDerivAt (g a e) (dg a e u) u:=by
  have N:2*u≠0:=by positivity
  have D:=(hasDerivAt_id' u).const_mul 2
  have E:=(hasDerivAt_const u (1:ℝ)).div D N
  have F:=(((hasDerivAt_id' u).const_mul (12*e)).div (H_jet a e u) hH)
  apply (E.sub F).congr_deriv
  unfold dg;field_simp [hu.ne',hH];ring
def S(P:Parameters)(a e u:ℝ):ℝ:=black P u*g a e u
def Sd(P:Parameters)(a e u:ℝ):ℝ:=blackD P u*g a e u+black P u*dg a e u
theorem S_jet(P:Parameters){a e u:ℝ}(hu:0<u)(hH:H a e u≠0):HasDerivAt (S P a e) (Sd P a e u) u:=
  (black_jet P u).fun_mul (g_jet hu hH)
def eff(P:Parameters)(a e u:ℝ):ℝ:=black P u*P.m*(a-2*e*u^2)/H a e u
theorem minus_H_pos(P:Parameters)(u:ℝ):0<H P.m P.d u:=by
  unfold H;have hm:=P.hm;have hd:=P.hd;positivity
theorem plus_H_pos(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):0<H 1 (-P.t) u:=by
  have dpos:=P.hd
  have E:0<P.d*(1-6*P.t):=by
    have B:=d_lower P
    unfold A at B hA
    nlinarith only [B,hA]
  have N:0<1-6*P.t:=(mul_pos_iff_of_pos_left dpos).mp E
  have h2:u^2≤1:=(pow_lt_one₀ hu.1.le hu.2 (by norm_num)).le
  unfold H
  nlinarith only [N,mul_nonneg P.ht (sub_nonneg.mpr h2)]
theorem minus_deformation(P:Parameters){u:ℝ}(hu:0<u):
    potentialMinus P u-black P u*Sd P P.m P.d u-S P P.m P.d u^2=eff P P.m P.d u:=by
  have N: H P.m P.d u≠0:=(minus_H_pos P u).ne'
  unfold potentialMinus minusPoly Sd S eff g dg
  field_simp [N,hu.ne']
  unfold black blackD H massC A
  ring
theorem plus_deformation(P:Parameters){u:ℝ}(hu:0<u)(hH:H 1 (-P.t) u≠0):
    potentialPlus P u-black P u*Sd P 1 (-P.t) u-S P 1 (-P.t) u^2=eff P 1 (-P.t) u:=by
  unfold potentialPlus plusPoly Sd S eff g dg
  field_simp [hH,hu.ne']
  unfold black blackD H massC A
  ring
#print axioms minus_deformation
#print axioms plus_deformation
end AdS5CFT4.Gauge.KICharged
