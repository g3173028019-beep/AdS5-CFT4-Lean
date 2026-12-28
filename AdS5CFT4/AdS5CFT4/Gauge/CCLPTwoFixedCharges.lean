import AdS5CFT4.Gauge.CCLPFixedD3Units
/-! General positive independent-spin CCLP fixed Q,J_a,J_b.
Reuse actual BPS charge normalizations from IndexHorizon, then solve
the original nonextremal conserved expressions without assuming
the BPS relation off the endpoint. Radius L=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real
open AdS5CFT4.SUSY.IndexHorizon
abbrev W:=ℝ×ℝ
abbrev V:=ℝ×W
abbrev x0:=rad2
abbrev X:=Xi
abbrev qb:=unitQ
abbrev ja:=unitJ
def jb(a b:ℝ):ℝ:=unitJ b a
def q(a b c d:ℝ):ℝ:=qb a b*X c*X d
def m(a b c d:ℝ):ℝ:=(ja a b*(X c)^2*X d-q a b c d*d*(1+c^2))/(2*c)
def Qnorm(c d qv:ℝ):ℝ:=qv/(X c*X d)
def Jnorm(c d qv mv:ℝ):ℝ:=(2*c*mv+qv*d*(1+c^2))/((X c)^2*X d)
def spin(a b c d:ℝ):ℝ:=ja a b*d*X c-jb a b*c*X d-qb a b*(d^2-c^2)
def P(a b:ℝ)(z:V):ℝ:=
  z.2.1*((z.1+z.2.1^2)*(z.1+z.2.2^2)*(1+z.1)+(q a b z.2.1 z.2.2)^2+
    2*z.2.1*z.2.2*q a b z.2.1 z.2.2)+z.1*q a b z.2.1 z.2.2*z.2.2*(1+z.2.1^2)-
    ja a b*z.1*(X z.2.1)^2*X z.2.2
def F(a b:ℝ)(z:V):W:=(P a b z,spin a b z.2.1 z.2.2)

theorem Xpos {a:ℝ}(ap:0<a)(au:a<1):0<X a:=AdS5CFT4.Gauge.CCLPFixed.Xpos ap au

theorem actual_charge_constraint {a b c d:ℝ}(cp:0<c)(cu:c<1)(dp:0<d)(du:d<1):
    Qnorm c d (q a b c d)=qb a b ∧
    Jnorm c d (q a b c d) (m a b c d)=ja a b ∧
    (Jnorm d c (q a b c d) (m a b c d)=jb a b ↔ spin a b c d=0):=by
  have C:=(Xpos cp cu).ne'
  have D:=(Xpos dp du).ne'
  refine ⟨?_,?_,?_⟩
  · unfold Qnorm q;field_simp [C,D]
  · unfold Jnorm m
    field_simp [C,D,cp.ne']
    ring
  · have E:c*X d*(Jnorm d c (q a b c d) (m a b c d)-jb a b)=spin a b c d:=by
      unfold Jnorm m q spin
      field_simp [C,D,cp.ne']
      ring
    constructor
    · intro e;rw [←E,e,sub_self,mul_zero]
    · intro h;rw [h] at E
      exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (mul_ne_zero cp.ne' D))

theorem actual_horizon_bind (a b x d:ℝ){c:ℝ}(cp:0<c):
    P a b (x,(c,d))=c*radial c d (q a b c d) (m a b c d) x:=by
  unfold P radial m
  dsimp
  field_simp [cp.ne']
  ring

theorem base_parameters {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):
    q a b a b=q0 a b ∧ m a b a b=m0 a b:=by
  have N:=factors ap bp au bu
  have Q:q a b a b=q0 a b:=by
    simp only [q,qb,unitQ,X,Xi,q0]
    field_simp [N.2.2.1,N.2.2.2]
    ring
  refine ⟨Q,?_⟩
  rw [m,Q]
  simp only [ja,unitJ,X,Xi,m0,q0]
  field_simp [ap.ne',N.2.2.1,N.2.2.2]
  ring

theorem base_constraints {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):
    F a b (x0 a b,(a,b))=(0,0):=by
  obtain ⟨Q,M⟩:=base_parameters ap au bp bu
  have J:Jnorm b a (q a b a b) (m a b a b)=jb a b:=by
    rw [Q,M]
    rw [show q0 a b=q0 b a by unfold q0;ring,show m0 a b=m0 b a by simp only [m0,q0];ring]
    simpa only [Jnorm,jphys,X,jb,one_mul] using (canonical (1:ℝ) bp ap bu au).2.1

  have S:spin a b a b=0:=(actual_charge_constraint (a:=a) (b:=b) ap au bp bu).2.2.mp J
  unfold F
  rw [actual_horizon_bind a b (x0 a b) b ap,Q,M,double_root,sub_self,zero_pow (by decide:2≠0),zero_mul,mul_zero,S]

#print axioms actual_charge_constraint
#print axioms base_parameters
#print axioms base_constraints
end AdS5CFT4.Gauge.CCLPTwoFixed
