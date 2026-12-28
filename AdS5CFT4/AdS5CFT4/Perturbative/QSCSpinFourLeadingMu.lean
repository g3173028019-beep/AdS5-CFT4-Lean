import AdS5CFT4.Perturbative.QSCSpinFourBaxter
/-! # Actual full weak-leading five-coordinate Pμ polynomial state
The leading quantities are rescaled by g² (the α normalization for
L=2); their leading Pfaffian is zero, not the unit Pfaffian of the
finite-coupling Pμ system. Implement the physical normalizations
(40)--(49) and verify ALL five exact leading shift equations (31).
A polynomial representative of the homogeneous freedom is selected;
this does not solve the finite-g gluing equations or higher loops. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex

def alpha0:ℂ:= -7*I/20
def A3:ℂ:= -20*I
def A4:ℂ:= -75*I
def leadingP(u:ℂ):Vec:=![0,1/u,A3,A4*u]
def F0(u:ℂ):ℂ:= -35*u^6/4+5*u^4/4+u^2
def scaledMu(u:ℂ):Mu:=
  ⟨-7*I*u^4/20-7*u^3/10+17*I*u^2/20+u/2-3*I/25,
   -28*u^5/5+14*I*u^4+16*u^3-10*I*u^2-12*u/5,
   -35*u^6/2+105*I*u^5/2+125*u^4/2-75*I*u^3/2-10*u^2,
   -875*u^7/12+6125*I*u^6/24+7375*u^5/24-6875*I*u^4/48+
      25*u^3/6-1825*I*u^2/112+1025*u/168-125*I/28,
   875*I*u^8/3+3500*u^7/3-3875*I*u^6/3-1625*I*u^4/2-
      7625*u^3/21-5125*I*u^2/42-625*u/7⟩

private theorem ipow5:I^5=I:=by rw [show 5=4+1 by decide,pow_add,I_pow_four,pow_one,one_mul]
private theorem ipow6:I^6= -1:=by rw [show 6=4+2 by decide,pow_add,I_pow_four,I_sq,one_mul]
private theorem ipow7:I^7= -I:=by rw [show 7=4+3 by decide,pow_add,I_pow_four,I_pow_three,one_mul]
private theorem ipow8:I^8=1:=by rw [show 8=4+4 by decide,pow_add,I_pow_four,one_mul]
private theorem ipow9:I^9=I:=by rw [show 9=8+1 by decide,pow_add,ipow8,pow_one,one_mul]

theorem mu1_literal(u:ℂ):(scaledMu u).a=alpha0*Q4 (u-I/2):=by
  unfold scaledMu alpha0 Q4 evenQuartic
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,ipow5] <;>ring

theorem mu2_literal(u:ℂ):(scaledMu u).b=u^2*((scaledMu (u+I)).a-(scaledMu u).a)+A3*u*(scaledMu u).a:=by
  unfold scaledMu A3
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,ipow5] <;>ring

theorem mu1_difference(u:ℂ):(scaledMu u).a-(scaledMu (u+I)).a=u-7*u^3/5:=by
  unfold scaledMu
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,ipow5,ipow6] <;>ring

theorem mu1_norm_jet:HasDerivAt (fun u:ℂ=>(scaledMu u).a-(scaledMu (u+I)).a) 1 0:=by
  simp_rw [mu1_difference]
  have H:HasDerivAt (fun u:ℂ=>u-(7/5)*u^3) (1-(7/5)*(3*(0:ℂ)^2)) 0:=
    (hasDerivAt_id (0:ℂ)).sub ((hasDerivAt_pow 3 (0:ℂ)).const_mul (7/5))
  convert H using 1 <;>first | (funext x;ring) | norm_num

theorem F0_from_Q(u:ℂ):
    F0 u=u^2*(I*u*(Q4 (u+I/2)-Q4 (u-I/2))+
      (Q4 (u+I/2)+Q4 (u-I/2))/2)/Q4 (I/2):=by
  rw [at_plus]
  unfold F0 Q4 evenQuartic
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,ipow5,ipow6] <;>ring

theorem F0_difference(u:ℂ):F0 (u+I/2)-F0 (u-I/2)=
    alpha0*A4*Q4 u*((u+I/2)^2-(u-I/2)^2):=by
  unfold F0 alpha0 A4 Q4 evenQuartic
  ring_nf
  simp only [I_sq,I_pow_three,I_pow_four,ipow5,ipow6] <;>ring

theorem mu3_literal(u:ℂ):(scaledMu u).c=A4*u^2*(scaledMu u).a-F0 u:=by
  unfold scaledMu A4 F0
  ring_nf
  simp only [I_sq] <;>ring

private theorem mu_ext (m n:Mu) (A:m.a=n.a) (B:m.b=n.b) (C:m.c=n.c)
    (D:m.d=n.d) (E:m.e=n.e):m=n:=by cases m;cases n;simp_all

set_option maxHeartbeats 1000000 in
theorem actual_full_recurrence {u:ℂ}(U:u≠0):
    scaledMu (u+I)=shift (scaledMu u) (leadingP u):=by
  apply mu_ext <;>
    simp [scaledMu,shift,leadingP,A3,A4] <;>
    field_simp [U] <;>ring_nf <;>
    simp only [I_sq,I_pow_three,I_pow_four,ipow5,ipow6,ipow7,ipow8,ipow9] <;>ring

theorem scaled_pf_zero(u:ℂ):pf (scaledMu u)=0:=by
  unfold pf scaledMu
  ring_nf
  simp only [I_sq] <;>ring

/-- The leading polynomial freedom preserves the whole five-row system
and scaled Pfaffian, not merely the eliminated second-order equation. -/
def addHomogeneous(c:ℂ)(m:Mu):Mu:=
  ⟨m.a,m.b,m.c,m.d+c*m.a,m.e+c*m.b⟩
theorem freedom_pf(c:ℂ)(m:Mu):pf (addHomogeneous c m)=pf m:=by unfold pf addHomogeneous;ring
theorem freedom_shift(c:ℂ)(m:Mu)(p:Vec)(Z:p 0=0):
    shift (addHomogeneous c m) p=addHomogeneous c (shift m p):=by
  unfold shift addHomogeneous
  congr 1 <;>simp [shift,addHomogeneous,Z] <;>ring

/-- The physical products of leading asymptotic coefficients in (16).
Here t=g² and Δ=6+(50/3)t; the coefficient of t in A1A4 is A4. -/
def asymA3(d:ℂ):ℂ:=((16-d^2)*(4-d^2))/(32*I)
def asymA14(d:ℂ):ℂ:=((-d^2)*(36-d^2))/(96*I)
theorem tree_A3:asymA3 6=A3:=by unfold asymA3 A3;field_simp [I_ne_zero];ring_nf;rw [I_sq];norm_num
theorem asym_first(t:ℂ):asymA14 (6+(50/3)*t)=
    t*A4+t^2*((-3125/6)*I+(-31250/27)*I*t+(-390625/486)*I*t^2):=by
  -- coefficients are supplied by exact expansion, not a finite-g fit
  unfold asymA14 A4
  field_simp [I_ne_zero]
  ring_nf
  simp only [I_sq]
  ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.actual_full_recurrence
#print axioms AdS5CFT4.Perturbative.QSC.scaled_pf_zero
#print axioms AdS5CFT4.Perturbative.QSC.F0_difference
