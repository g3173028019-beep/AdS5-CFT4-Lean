import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
/-! Selected two-charge spherical STU uplift, with fixed q2,q3>0,
and horizon r+=ε h. The exact metric is the given type-IIB uplift
(Cvetič et al. hep-th/9903214). We do not assume a BTZ factor.
The original time and uncharged angle are both divided by ε,
the charged angles corotate with the actual r=0 electric shift.
At positive ε all terms, including time-angle mixing, are retained. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUEVH
open Real

structure Params where
  L : ℝ
  q : ℝ
  p : ℝ
  h : ℝ
  Lpos : 0<L
  qpos : 0<q
  ppos : 0<p
  hpos : 0<h

variable (P:Params)
def c:ℝ:=1+(P.q+P.p)/P.L^2
def crit:ℝ:=P.q*P.p/P.L^2
def mass(e:ℝ):ℝ:=crit P+(e*P.h)^2*(c P+(e*P.h)^2/P.L^2)
def Hq(r:ℝ):ℝ:=1+P.q/r^2
def Hp(r:ℝ):ℝ:=1+P.p/r^2
def f(e r:ℝ):ℝ:=1-mass P e/r^2+r^2/P.L^2*Hq P r*Hp P r
def F(e x:ℝ):ℝ:=(1-P.h^2/x^2)*(c P+e^2*(x^2+P.h^2)/P.L^2)
def D(e x:ℝ):ℝ:=sqrt ((e^2*x^2+P.q)*(e^2*x^2+P.p))
def A(q m:ℝ):ℝ:=sqrt (q*(m+q))
def u1(u v:ℝ):ℝ:=sqrt (1-u^2-v^2)
def Γ(r u v:ℝ):ℝ:=u1 u v^2+u^2/Hq P r+v^2/Hp P r
def Γs(e x u v:ℝ):ℝ:=u1 u v^2+u^2*(e^2*x^2)/(e^2*x^2+P.q)+v^2*(e^2*x^2)/(e^2*x^2+P.p)
def W(e x u v:ℝ):ℝ:=sqrt (Γs P e x u v)
def cpos:0<c P:=by unfold c;positivity [P.qpos,P.ppos,P.Lpos]
theorem Dpos(e x:ℝ):0<D P e x:=by unfold D;positivity [P.qpos,P.ppos]
theorem Fpos(e:ℝ){x:ℝ}(X:P.h<x):0<F P e x:=by
  have Xp:0<x:=lt_trans P.hpos X
  have M:0<x^2-P.h^2:=sub_pos.mpr (sq_lt_sq₀ P.hpos.le Xp.le |>.mpr X)
  unfold F
  have B:0<1-P.h^2/x^2:=by
    rw [show 1-P.h^2/x^2=(x^2-P.h^2)/x^2 by field_simp [Xp.ne']]
    positivity
  positivity [cpos P]

theorem f_exact{e x:ℝ}(E:0<e)(X:0<x):f P e (e*x)=F P e x:=by
  unfold f mass crit Hq Hp F c
  field_simp [E.ne',X.ne',P.Lpos.ne'] <;>ring

theorem horizon{e:ℝ}(E:0<e):f P e (e*P.h)=0:=by
  rw [f_exact P E P.hpos]
  unfold F
  rw [div_self (pow_ne_zero _ P.hpos.ne'),sub_self,zero_mul]

theorem sqrt_product{e x:ℝ}(E:0<e)(X:0<x):
    sqrt (Hq P (e*x)*Hp P (e*x))=D P e x/(e^2*x^2):=by
  have R:0<e^2*x^2:=by positivity
  have Q:0<e^2*x^2+P.q:=by positivity [P.qpos]
  have B:0<e^2*x^2+P.p:=by positivity [P.ppos]
  apply (sqrt_eq_iff_eq_sq (by unfold Hq Hp;positivity [P.qpos,P.ppos]) (by positivity [Dpos P e x])).mpr
  rw [div_pow,D,sq_sqrt (mul_nonneg Q.le B.le)]
  unfold Hq Hp
  field_simp [E.ne',X.ne'] <;>ring

theorem gamma_exact{e x:ℝ}(E:0<e)(X:0<x)(u v:ℝ):
    Γ P (e*x) u v=Γs P e x u v:=by
  unfold Γ Γs Hq Hp
  have Q:0<e^2*x^2+P.q:=by positivity [P.qpos]
  have B:0<e^2*x^2+P.p:=by positivity [P.ppos]
  field_simp [E.ne',X.ne',Q.ne',B.ne'] <;>ring

theorem Wpos(e x u v:ℝ)(UV:0<1-u^2-v^2):0<W P e x u v:=by
  unfold W Γs u1
  positivity [P.qpos,P.ppos]

structure Vel where
  dt : ℝ
  dr : ℝ
  dψ : ℝ
  du : ℝ
  dv : ℝ
  dα : ℝ
  dβ : ℝ
  dn : Fin 3→ℝ

def inner3(v w:Fin 3→ℝ):ℝ:=∑i,v i*w i
def d1(u v:ℝ)(a:Vel):ℝ:=-(u*a.du+v*a.dv)/u1 u v
def pull(e:ℝ)(a:Vel):Vel:=
  ⟨a.dt/e,e*a.dr,a.dψ/e,a.du,a.dv,
    a.dα-A P.q (mass P e)*a.dt/(P.q*P.L*e),
    a.dβ-A P.p (mass P e)*a.dt/(P.p*P.L*e),a.dn⟩

/-- The original ten-dimensional STU bilinear. Cancelling the
overall powers of H in Δ gives this form directly; the unit S³
is measured by its orthonormal tangent chart. r,φ1,φ2,φ3 are
the ORIGINAL radial and angular coordinates before any scaling. -/
def original(e r u v:ℝ)(a b:Vel):ℝ:=
  let D0:=sqrt (Hq P r*Hp P r)
  let W0:=sqrt (Γ P r u v)
  let a2:=a.dα+A P.q (mass P e)*a.dt/((r^2+P.q)*P.L)
  let b2:=b.dα+A P.q (mass P e)*b.dt/((r^2+P.q)*P.L)
  let a3:=a.dβ+A P.p (mass P e)*a.dt/((r^2+P.p)*P.L)
  let b3:=b.dβ+A P.p (mass P e)*b.dt/((r^2+P.p)*P.L)
  W0*(-f P e r/D0*a.dt*b.dt+D0/f P e r*a.dr*b.dr+D0*r^2*inner3 a.dn b.dn)+
  P.L^2/(D0*W0)*(d1 u v a*d1 u v b+u1 u v^2*a.dψ*b.dψ)+
  P.L^2*Hq P r/(D0*W0)*(a.du*b.du+u^2*a2*b2)+
  P.L^2*Hp P r/(D0*W0)*(a.dv*b.dv+v^2*a3*b3)

def shift(q e x:ℝ):ℝ:=-e*A q (mass P e)*x^2/(q*(e^2*x^2+q)*P.L)

def scaled(e x u v:ℝ)(a b:Vel):ℝ:=
  let d:=D P e x
  let w:=W P e x u v
  let a2:=a.dα+shift P P.q e x*a.dt
  let b2:=b.dα+shift P P.q e x*b.dt
  let a3:=a.dβ+shift P P.p e x*a.dt
  let b3:=b.dβ+shift P P.p e x*b.dt
  w*(-(x^2*F P e x)/d*a.dt*b.dt+d/(x^2*F P e x)*a.dr*b.dr+d*inner3 a.dn b.dn)+
  P.L^2/(d*w)*(e^2*x^2*d1 u v a*d1 u v b+x^2*u1 u v^2*a.dψ*b.dψ)+
  P.L^2*(e^2*x^2+P.q)/(d*w)*(a.du*b.du+u^2*a2*b2)+
  P.L^2*(e^2*x^2+P.p)/(d*w)*(a.dv*b.dv+v^2*a3*b3)

theorem charged_angle_exact{q e x:ℝ}(Q:0<q)(E:0<e)(a:Vel):
    a.dα-A q (mass P e)*a.dt/(q*P.L*e)+A q (mass P e)*(a.dt/e)/(((e*x)^2+q)*P.L)=
       a.dα+shift P q e x*a.dt:=by
  have R:0<e^2*x^2+q:=by positivity
  unfold shift
  rw [mul_pow]
  field_simp [Q.ne',P.Lpos.ne',E.ne',R.ne'] <;>ring

theorem actual_pullback{e x u v:ℝ}(E:0<e)(X:P.h<x)(UV:0<1-u^2-v^2)(a b:Vel):
    original P e (e*x) (u) v (pull P e a) (pull P e b)=scaled P e x u v a b:=by
  have posx:0<x:=lt_trans P.hpos X
  have dp:D P e x≠0:=(Dpos P e x).ne'
  have wp:W P e x u v≠0:=(Wpos P e x u v UV).ne'
  have fp:F P e x≠0:=(Fpos P e X).ne'
  have Q:0<e^2*x^2+P.q:=by positivity [P.qpos]
  have B:0<e^2*x^2+P.p:=by positivity [P.ppos]
  unfold original scaled
  rw [sqrt_product P E posx,gamma_exact P E posx,f_exact P E posx]
  change _=_
  dsimp only [pull,d1]
  have aQ:=charged_angle_exact P (x:=x) P.qpos E a
  have bQ:=charged_angle_exact P (x:=x) P.qpos E b
  let aa:Vel:={a with dα:=a.dβ}
  let bb:Vel:={b with dα:=b.dβ}
  have aP:=charged_angle_exact P (x:=x) P.ppos E aa
  have bP:=charged_angle_exact P (x:=x) P.ppos E bb
  dsimp only [aa,bb] at aP bP
  rw [aQ,bQ,aP,bP]
  unfold Hq Hp
  change _=_
  rw [←show W P e x u v=sqrt (Γs P e x u v) from rfl]
  field_simp [E.ne',posx.ne',dp,wp,fp,Q.ne',B.ne',P.Lpos.ne',(sqrt_pos.mpr UV).ne'] <;>ring

#print axioms horizon
#print axioms actual_pullback
end AdS5CFT4.Moduli.SphereSTUEVH
