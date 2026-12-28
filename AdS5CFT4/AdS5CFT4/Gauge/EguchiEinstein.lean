import AdS5CFT4.Gauge.EguchiMetric
import AdS5CFT4.Gauge.EguchiRicciFull
/-! Physical original Einstein contraction for Eguchi-Hanson-AdS5.
No Ricci component is supplied: the original five orthonormal
scale jets and the genuine S3 angular brackets enter the previously
computed general biaxial curvature contraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.Eguchi
open Real
open scoped BigOperators
theorem actual_angular_scales {a r:ℝ}(ap:0<a)(rp:a<r):
    2*(r*sqrt (f a r))/r^2=u a r ∧ 2/(r*sqrt (f a r))=v a r:=by
  unfold u v
  constructor
  · field_simp [(ap.trans rp).ne'] <;>ring
  · rfl
theorem qdiff {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i:Ix):
    DifferentiableAt ℝ (fun x=>q L a x i) r:=by
  unfold q
  exact (W_jet lp ap rp).differentiableAt.mul (A_jet lp ap rp i).differentiableAt
theorem udiff {a r:ℝ}(ap:0<a)(rp:a<r):
    DifferentiableAt ℝ (u a) r:=by
  unfold u
  exact (((f_jet (a:=a) (ap.trans rp)).differentiableAt.sqrt (fpos ap rp).ne').const_mul _).div differentiableAt_id (ap.trans rp).ne'
theorem vdiff {a r:ℝ}(ap:0<a)(rp:a<r):
    DifferentiableAt ℝ (v a) r:=by
  unfold v
  exact (differentiableAt_const (c:=(2:ℝ))).div
    (differentiableAt_id.mul ((f_jet (a:=a) (ap.trans rp)).differentiableAt.sqrt (fpos ap rp).ne'))
    (by positivity [fpos ap rp,ap.trans rp])
def du(L a r:ℝ):ℝ:=W L a r*deriv (u a) r
def dv(L a r:ℝ):ℝ:=W L a r*deriv (v a) r
theorem br_linear_jet {x:ℝ}{qf:ℝ→Ix→ℝ}{uf vf:ℝ→ℝ}{qd:Ix→ℝ}{ud vd:ℝ}
    (Q:∀i,HasDerivAt (fun y=>qf y i) (qd i) x)(U:HasDerivAt uf ud x)(V:HasDerivAt vf vd x)(a b c:Ix):
    HasDerivAt (fun y=>br (qf y) (uf y) (vf y) a b c) (br qd ud vd a b c) x:=by
  unfold br angularBr
  have A:HasDerivAt (fun y=>if a=4∧b≠4∧b=c then -qf y b else 0)
      (if a=4∧b≠4∧b=c then -qd b else 0) x:=by split_ifs <;> first | exact (Q b).neg | exact hasDerivAt_const _ _
  have B:HasDerivAt (fun y=>if b=4∧a≠4∧a=c then qf y a else 0)
      (if b=4∧a≠4∧a=c then qd a else 0) x:=by split_ifs <;>first | exact Q a | exact hasDerivAt_const _ _
  have C:HasDerivAt (fun y=>if a=1∧b=2∧c=3 then uf y else 0) (if a=1∧b=2∧c=3 then ud else 0) x:=by split_ifs <;>first | exact U | exact hasDerivAt_const _ _
  have D:HasDerivAt (fun y=>if a=2∧b=1∧c=3 then -uf y else 0) (if a=2∧b=1∧c=3 then -ud else 0) x:=by split_ifs <;>first | exact U.neg | exact hasDerivAt_const _ _
  have E:HasDerivAt (fun y=>if (a=2∧b=3∧c=1)∨(a=3∧b=1∧c=2) then vf y else 0)
      (if (a=2∧b=3∧c=1)∨(a=3∧b=1∧c=2) then vd else 0) x:=by split_ifs <;>first | exact V | exact hasDerivAt_const _ _
  have F:HasDerivAt (fun y=>if (a=3∧b=2∧c=1)∨(a=1∧b=3∧c=2) then -vf y else 0)
      (if (a=3∧b=2∧c=1)∨(a=1∧b=3∧c=2) then -vd else 0) x:=by split_ifs <;>first | exact V.neg | exact hasDerivAt_const _ _
  exact (A.fun_add B).fun_add (((C.fun_add D).fun_add E).fun_add F)
theorem gamma_jet {x:ℝ}{qf:ℝ→Ix→ℝ}{uf vf:ℝ→ℝ}{qd:Ix→ℝ}{ud vd:ℝ}
    (Q:∀i,HasDerivAt (fun y=>qf y i) (qd i) x)(U:HasDerivAt uf ud x)(V:HasDerivAt vf vd x)(a b c:Ix):
    HasDerivAt (fun y=>Γ (qf y) (uf y) (vf y) a b c) (Γ qd ud vd a b c) x:=by
  unfold Γ
  exact (((((br_linear_jet Q U V a b c).const_mul (η c)).fun_sub
    ((br_linear_jet Q U V b c a).const_mul (η a))).fun_add
    ((br_linear_jet Q U V c a b).const_mul (η b))).const_mul (η c)).div_const 2
theorem gamma_scale(q:Ix→ℝ)(u v k:ℝ)(a b c:Ix):
    Γ (fun i=>k*q i) (k*u) (k*v) a b c=k*Γ q u v a b c:=by
  have E(a b c:Ix):br (fun i=>k*q i) (k*u) (k*v) a b c=k*br q u v a b c:=by
    unfold br angularBr
    simp only [mul_add,mul_ite,mul_neg,mul_zero,neg_mul]
  unfold Γ
  rw [E,E,E]
  ring
theorem actual_connection_derivative {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i j k:Ix):
    W L a r*deriv (fun x=>Γ (q L a x) (u a x) (v a x) i j k) r=
      Γ (dq L a r) (du L a r) (dv L a r) i j k:=by
  have E:=gamma_jet (fun i=>(qdiff lp ap rp i).hasDerivAt) (udiff ap rp).hasDerivAt (vdiff ap rp).hasDerivAt i j k
  rw [E.deriv,←gamma_scale]
  unfold du dv
  simp_rw [actual_q_jet lp ap rp]
/- Actual curved radial derivative enters the original connection,
and the chosen slice frame has no angular derivatives of coefficients. -/
def originalRic(L a r:ℝ)(i j:Ix):ℝ:=
  ∑c:Ix,((if c=4 then W L a r*deriv (fun x=>Γ (q L a x) (u a x) (v a x) i j c) r else 0)-
    (if i=4 then W L a r*deriv (fun x=>Γ (q L a x) (u a x) (v a x) c j c) r else 0)+
    ∑m:Ix,(Γ (q L a r) (u a r) (v a r) i j m*Γ (q L a r) (u a r) (v a r) c m c-
    Γ (q L a r) (u a r) (v a r) c j m*Γ (q L a r) (u a r) (v a r) i m c-
    br (q L a r) (u a r) (v a r) c i m*Γ (q L a r) (u a r) (v a r) m j c))
theorem original_ricci_formula {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i j:Ix):
    originalRic L a r i j=ric (q L a r) (dq L a r) (u a r) (v a r) (du L a r) (dv L a r) i j:=by
  unfold originalRic ric curv
  simp_rw [actual_connection_derivative lp ap rp]
theorem curvature_angular_sq {a r:ℝ}(ap:0<a)(rp:a<r):
    u a r^2=4*f a r/r^2 ∧ u a r*v a r=4/r^2:=by
  have F:=fpos ap rp
  unfold u v
  constructor
  · rw [div_pow,mul_pow,sq_sqrt F.le];ring
  · field_simp [(ap.trans rp).ne',(sqrt_pos.mpr F).ne'] <;>ring
theorem actual_Einstein {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i j:Ix):
    originalRic L a r i j=(if i=j then -4/L^2*η i else 0):=by
  rw [original_ricci_formula lp ap rp,actual_Ricci]
  split_ifs with H
  · have F:=fpos ap rp
    have G:=gpos L r
    have R:=ap.trans rp
    have W2:W L a r^2=f a r*g L r:=sq_sqrt (mul_pos F G).le
    have Qsq(i:Ix):q L a r i^2=f a r*g L r*(A (f a r) (g L r) r i)^2:=by
      unfold q;rw [mul_pow,W2]
    have Qprod(i:Ix):q L a r i*qsum (q L a r)=
        f a r*g L r*A (f a r) (g L r) r i*
          (A (f a r) (g L r) r 0+A (f a r) (g L r) r 1+A (f a r) (g L r) r 2+A (f a r) (g L r) r 3):=by
      unfold q qsum
      calc
        _=W L a r^2*A (f a r) (g L r) r i*
          (A (f a r) (g L r) r 0+A (f a r) (g L r) r 1+A (f a r) (g L r) r 2+A (f a r) (g L r) r 3):=by ring
        _=_:=by rw [W2]
    have U:=curvature_angular_sq ap rp
    unfold diagRic
    simp_rw [Qsq,Qprod,U.1,U.2]
    have GG:4*(g L r-1)/r^2=4/L^2:=by unfold g;field_simp [lp.ne',R.ne'] <;>ring
    rw [show -4/L^2= -(4/L^2) by ring,←GG]
    fin_cases i <;>norm_num [dq,A,AD,Wd,η] <;>field_simp [R.ne',F.ne',G.ne'] <;>ring
  · rfl
#print axioms actual_connection_derivative
#print axioms actual_Einstein
end AdS5CFT4.Gauge.Eguchi
