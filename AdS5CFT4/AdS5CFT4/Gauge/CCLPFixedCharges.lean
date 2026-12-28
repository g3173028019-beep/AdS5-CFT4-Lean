import AdS5CFT4.Gauge.CCLPRadial
/-! Fixed physical electric Page charge and EACH equal angular momentum
on the near-extremal equal-spin CCLP family, radius L=1. We use the
original Komar J and Q expressions of hep-th/0506029v1 (10),(11);
the positive Page orientation was independently verified previously.
Do not substitute the BPS mass relation away from the BPS point. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real
abbrev V:=ℝ×ℝ

def X (a:ℝ):ℝ:=1-a^2
def x0 (a:ℝ):ℝ:=a^2+2*a
def q0 (a:ℝ):ℝ:=2*a*(1+a)^2
def m0 (a:ℝ):ℝ:=q0 a*(1+2*a)
def qBar(a:ℝ):ℝ:=2*a/(1-a)^2
def jBar(a:ℝ):ℝ:=2*a^2*(a+3)/(1-a)^3
def q(a b:ℝ):ℝ:=qBar a*(X b)^2
def m(a b:ℝ):ℝ:=(jBar a*(X b)^3/b-q a b*(1+b^2))/2
def Qnorm(b qv:ℝ):ℝ:=qv/(X b)^2
def Jnorm(b qv mv:ℝ):ℝ:=b*(2*mv+qv*(1+b^2))/(X b)^3
def Qphys(G b qv:ℝ):ℝ:=sqrt 3*π/(4*G)*Qnorm b qv
def Jphys(G b qv mv:ℝ):ℝ:=π/(4*G)*Jnorm b qv mv
def horizonP(b qv mv x:ℝ):ℝ:=(x+b^2)^2*(1+x)+qv^2+2*b^2*qv-2*mv*x
-- Cleared by b only after obtaining exact fixed-charge branch:
def eqP(a:ℝ)(z:V):ℝ:=
   z.2*((z.1+z.2^2)^2*(1+z.1)+q a z.2^2+2*z.2^2*q a z.2+
       z.1*q a z.2*(1+z.2^2))-jBar a*z.1*(X z.2)^3

theorem Xpos {a:ℝ}(ap:0<a)(au:a<1):0<X a:=by unfold X; nlinarith [mul_pos (by linarith:0<1-a) (by positivity:0<1+a)]
theorem base_bind(a:ℝ):
    x0 a=AdS5CFT4.Gauge.CCLP.h a a ∧ q0 a=AdS5CFT4.Gauge.CCLP.charge a a ∧
    m0 a=AdS5CFT4.Gauge.CCLP.mass a a:=by
  simp only [x0,q0,m0,AdS5CFT4.Gauge.CCLP.h,AdS5CFT4.Gauge.CCLP.charge,AdS5CFT4.Gauge.CCLP.mass,
    AdS5CFT4.SUSY.IndexHorizon.rad2,AdS5CFT4.SUSY.IndexHorizon.q0,AdS5CFT4.SUSY.IndexHorizon.m0]
  exact ⟨by ring,by ring,by ring⟩

theorem fixed_base {a:ℝ}(ap:0<a)(au:a<1):
    q a a=q0 a ∧ m a a=m0 a:=by
  have an:1-a≠0:=by linarith
  have E:q a a=q0 a:=by unfold q qBar X q0;field_simp [an];ring
  refine ⟨E,?_⟩
  rw [m,E]
  simp only [jBar,X,q0,m0]
  field_simp [an,ap.ne']
  ring

theorem actual_fixed_physical {a b:ℝ}(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)(G:ℝ):
    Qnorm b (q a b)=qBar a ∧ Jnorm b (q a b) (m a b)=jBar a ∧
    Qphys G b (q a b)=Qphys G a (q0 a) ∧
    Jphys G b (q a b) (m a b)=Jphys G a (q0 a) (m0 a):=by
  have Q (b:ℝ)(B:0<b)(U:b<1):Qnorm b (q a b)=qBar a:=by
    unfold Qnorm q
    field_simp [(Xpos B U).ne']
  have J (b:ℝ)(B:0<b)(U:b<1):Jnorm b (q a b) (m a b)=jBar a:=by
    unfold Jnorm m
    field_simp [(Xpos B U).ne',B.ne']
    ring
  obtain ⟨E,F⟩:=fixed_base ap au
  refine ⟨Q b bp bu,J b bp bu,?_,?_⟩
  · unfold Qphys
    rw [Q b bp bu,←E,Q a ap au]
  · unfold Jphys
    rw [J b bp bu,←E,←F,J a ap au]

theorem exact_horizon_bind (a x:ℝ){b:ℝ}(bp:0<b):
    eqP a (x,b)=b*horizonP b (q a b) (m a b) x :=by
  unfold eqP horizonP m
  dsimp
  field_simp [bp.ne']
  ring

theorem actual_BPS_factor(a x:ℝ):
    horizonP a (q0 a) (m0 a) x=(x-x0 a)^2*(x+(1+2*a)^2):=by
  simp only [horizonP,q0,m0,x0]
  ring

theorem actual_base_root {a:ℝ}(ap:0<a)(au:a<1):eqP a (x0 a,a)=0:=by
  rw [exact_horizon_bind a (x0 a) ap,(fixed_base ap au).1,(fixed_base ap au).2,actual_BPS_factor]
  ring

#print axioms base_bind
#print axioms actual_fixed_physical
#print axioms exact_horizon_bind
#print axioms actual_BPS_factor
end AdS5CFT4.Gauge.CCLPFixed
