import AdS5CFT4.Moduli.SphereSTUEVHMetric
/-! Keeping the two actual charge parameters fixed, the exact
rescaled original ten-dimensional tensor tends a warped BTZ
times a seven-dimensional transverse metric. No BPS assumption:
the critical mass is q p/L²>0. All tangent combinations converge
locally for μ1>0, x>h, including the charged shifts. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUEVH
open Real Filter Set
open scoped Topology

variable (P:Params)
def Q:ℝ:=sqrt (P.q*P.p)
def ellSq:ℝ:=Q P/c P
def Rcoord(x:ℝ):ℝ:=P.L*x/sqrt (Q P)
def timeScale:ℝ:=sqrt (Q P)/P.L
def btzF(R:ℝ):ℝ:=(R^2-Rcoord P P.h^2)/ellSq P

theorem Qpos:0<Q P:=by unfold Q;positivity [P.qpos,P.ppos]
theorem Qsq:Q P^2=P.q*P.p:=sq_sqrt (by positivity [P.qpos,P.ppos])
theorem Dzero(x:ℝ):D P 0 x=Q P:=by simp [D,Q]
theorem Wzero(x u v:ℝ):W P 0 x u v=u1 u v:=by simp [W,Γs,u1,sqrt_sq (sqrt_nonneg _)]

theorem btz_D_exact{x:ℝ}(X:P.h<x):
    btzF P (Rcoord P x)=c P*P.L^2*(x^2-P.h^2)/(Q P)^2:=by
  have Qp:=Qpos P
  unfold btzF Rcoord ellSq
  rw [div_pow,div_pow,sq_sqrt Qp.le]
  field_simp [Qp.ne',P.Lpos.ne',(cpos P).ne'] <;>ring

def btz(x:ℝ)(a b:Vel):ℝ:=
  let bF:=btzF P (Rcoord P x);
  -bF*(timeScale P*a.dt)*(timeScale P*b.dt)+
  (P.L/sqrt (Q P)*a.dr)*(P.L/sqrt (Q P)*b.dr)/bF+
  Rcoord P x^2*a.dψ*b.dψ

def transverse(u v:ℝ)(a b:Vel):ℝ:=
  let w:=u1 u v
  Q P*w*inner3 a.dn b.dn+
  P.L^2*P.q/(Q P*w)*(a.du*b.du+u^2*a.dα*b.dα)+
  P.L^2*P.p/(Q P*w)*(a.dv*b.dv+v^2*a.dβ*b.dβ)

theorem exact_zero{x u v:ℝ}(X:P.h<x)(UV:0<1-u^2-v^2)(a b:Vel):
    scaled P 0 x u v a b=u1 u v*btz P x a b+transverse P u v a b:=by
  have Qp:=Qpos P
  have Xp:0<x:=lt_trans P.hpos X
  have M:0<x^2-P.h^2:=sub_pos.mpr ((sq_lt_sq₀ P.hpos.le Xp.le).mpr X)
  have Up:0<u1 u v:=sqrt_pos.mpr UV
  have sqrtQ:=sq_sqrt Qp.le
  have tf:x^2*F P 0 x=c P*(x^2-P.h^2):=by
    unfold F
    simp only [zero_pow (by decide:2≠0),zero_mul,zero_div,add_zero]
    field_simp [Xp.ne'] <;>ring
  unfold scaled btz transverse
  rw [Dzero,Wzero,btz_D_exact P X]
  simp only [shift,neg_zero,zero_mul,zero_div,zero_add,add_zero,zero_pow (by decide:2≠0)]
  rw [tf]
  unfold Rcoord timeScale
  field_simp [Qp.ne',(sqrt_pos.mpr Qp).ne',P.Lpos.ne',(cpos P).ne',M.ne',Up.ne']
  ring_nf
  rw [sqrtQ,show (sqrt (Q P))^4=(Q P)^2 by rw [show (sqrt (Q P))^4=((sqrt (Q P))^2)^2 by ring,sqrtQ]]
  ring

theorem original_limit{x u v:ℝ}(X:P.h<x)(UV:0<1-u^2-v^2)(a b:Vel):
    Tendsto (fun e=>original P e (e*x) u v (pull P e a) (pull P e b))
      (𝓝[>] (0:ℝ)) (𝓝 (u1 u v*btz P x a b+transverse P u v a b)):=by
  have C:ContinuousAt (fun e=>scaled P e x u v a b) 0:=by
    have posx:0<x:=lt_trans P.hpos X
    have dp:D P 0 x≠0:=(Dpos P 0 x).ne'
    have wp:W P 0 x u v≠0:=(Wpos P 0 x u v UV).ne'
    have fp:F P 0 x≠0:=(Fpos P 0 X).ne'
    have cp:D P 0 x*W P 0 x u v≠0:=mul_ne_zero dp wp
    have sx:x^2*F P 0 x≠0:=mul_ne_zero (pow_ne_zero _ posx.ne') fp
    have d1p:u1 u v≠0:=(sqrt_pos.mpr UV).ne'
    unfold scaled shift A mass
    dsimp only
    have dC:Continuous (fun e=>D P e x):=by unfold D;fun_prop
    have wC:ContinuousAt (fun e=>W P e x u v) 0:=by unfold W Γs;fun_prop (disch:=simp;positivity [P.qpos,P.ppos])
    have fC:Continuous (fun e=>F P e x):=by unfold F;fun_prop
    have aC:Continuous (fun e=>A P.q (mass P e)):=by unfold A mass;fun_prop
    have bC:Continuous (fun e=>A P.p (mass P e)):=by unfold A mass;fun_prop
    have dq:P.q*((0:ℝ)^2*x^2+P.q)*P.L≠0:=by positivity [P.qpos,P.Lpos]
    have dr:P.p*((0:ℝ)^2*x^2+P.p)*P.L≠0:=by positivity [P.ppos,P.Lpos]
    fun_prop (disch:=first | exact dp | exact wp | exact fp | exact sx | exact cp | exact d1p | exact dq | exact dr | exact (pow_ne_zero 2 P.Lpos.ne'))
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [exact_zero P X UV a b] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε E
  exact (actual_pullback P E X UV a b).symm

def angleScale(e φ:ℝ):ℝ:=e*φ
def pinchedPeriod(e:ℝ):ℝ:=2*Real.pi*e

theorem actual_period(e φ:ℝ):
    angleScale e (φ+2*Real.pi)-angleScale e φ=pinchedPeriod e:=by unfold angleScale pinchedPeriod;ring
theorem period_limit:Tendsto pinchedPeriod (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have C:Continuous pinchedPeriod:=by unfold pinchedPeriod;fun_prop
  simpa [pinchedPeriod] using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

#print axioms exact_zero
#print axioms original_limit
#print axioms actual_period
end AdS5CFT4.Moduli.SphereSTUEVH
