import AdS5CFT4.Moduli.D3EuclideanRicci
/-! Actual original static Euclidean Christoffel for an independent
positive lapse N(r) and constrained spherical spatial profile f(r).
No vacuum lapse relation N²=f is imposed. The angular correction
is reused from the verified noncommuting unit S³ frame. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOffshell
open Real Filter Set
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global (koszulCorrection koszul_exact angular bracketCoeff)
open scoped Topology
def diag(N f:ℝ→ℝ)(u:ℝ):Ix→ℝ
  | v=>(N u)^2
  | r=>(f u)⁻¹
  | x _=>u^2
def gamma(N f:ℝ→ℝ)(u:ℝ)(k a b:Ix):ℝ:=
  (diag N f u k)⁻¹/2*((if a=r∧k=b then deriv (fun t=>diag N f t k) u else 0)+
    (if b=r∧k=a then deriv (fun t=>diag N f t k) u else 0)-
    (if k=r∧a=b then deriv (fun t=>diag N f t a) u else 0))+
    koszulCorrection u (f u) k a b
def sym(u N ND f d:ℝ):Ix→Ix→Ix→ℝ
  | v,v,r | v,r,v=>ND/N
  | r,v,v=> -f*N*ND
  | r,r,r=> -d/(2*f)
  | r,x i,x j=>if i=j then -f*u else 0
  | x i,r,x j | x i,x j,r=>if i=j then 1/u else 0
  | x k,x i,x j=>AdS4CFT3.OneLoop.Frame.eps i j k
  | _,_,_=>0
theorem actual_symbols {u d ND:ℝ}{N f:ℝ→ℝ}(up:0<u)(np:0<N u)(fp:0<f u)
    (Jn:HasDerivAt N ND u)(Jf:HasDerivAt f d u)(k a b:Ix):
    gamma N f u k a b=sym u (N u) ND (f u) d k a b:=by
  have di:deriv (fun t=>(f t)⁻¹) u= -d/(f u)^2:=(Jf.inv fp.ne').deriv
  have dn:deriv (fun t=>(N t)^2) u=2*N u*ND:=by
    change deriv (N^2) u=_
    simpa using (Jn.pow 2).deriv
  have du:deriv (fun t:ℝ=>t^2) u=2*u:=by simpa using ((hasDerivAt_id' u).pow 2).deriv
  rw [gamma,koszul_exact up]
  cases k <;>cases a <;>cases b <;>simp [diag,dn,di,du,sym,angular]
  all_goals repeat' split_ifs at *
  all_goals try simp_all
  all_goals field_simp [fp.ne',np.ne',up.ne'] <;>ring
def gammaTrace(N f:ℝ→ℝ)(u:ℝ)(a:Ix):ℝ:=sum5 (fun k=>gamma N f u k k a)
def ricDiag(N f:ℝ→ℝ)(u:ℝ)(a:Ix):ℝ:=
  deriv (fun t=>gamma N f t r a a) u-
  (if a=r then deriv (fun t=>gammaTrace N f t a) u else 0)+
  sum5 (fun k=>sum5 (fun l=>
     gamma N f u k k l*gamma N f u l a a-
     gamma N f u k a l*gamma N f u l k a-
     bracketCoeff l k a*gamma N f u k l a))
def radialPiece(u N ND NDD f d dd:ℝ):Ix→ℝ
  | v=> -d*N*ND-f*(ND^2+N*NDD)
  | r=> -(dd*f-d^2)/(2*f^2)
  | x _=> -d*u-f
theorem actual_radial_piece {N J f d:ℝ→ℝ}{u h NDD dd:ℝ}
    (up:0<u)(uh:h<u)(np:0<N u)(fp:0<f u)
    (Jn:∀t>h,HasDerivAt N (J t) t)(Jf:∀t>h,HasDerivAt f (d t) t)
    (Kn:HasDerivAt J NDD u)(Kf:HasDerivAt d dd u)(a:Ix):
    deriv (fun t=>gamma N f t r a a) u=radialPiece u (N u) (J u) NDD (f u) (d u) dd a:=by
  have ev:(fun t=>gamma N f t r a a)=ᶠ[𝓝 u](fun t=>sym t (N t) (J t) (f t) (d t) r a a):=by
    filter_upwards [eventually_gt_nhds up,eventually_gt_nhds uh,
      (Jn u uh).continuousAt (Ioi_mem_nhds np),(Jf u uh).continuousAt (Ioi_mem_nhds fp)] with t tu th tn tf
    exact actual_symbols tu tn tf (Jn t th) (Jf t th) r a a
  rw [ev.deriv_eq]
  cases a <;>simp only [sym,radialPiece,ite_true]
  · apply HasDerivAt.deriv
    apply ((((Jf u uh).neg.mul (Jn u uh)).mul Kn)).congr_deriv
    simp only [Pi.neg_apply,Pi.mul_apply];ring
  · apply HasDerivAt.deriv
    apply (Kf.neg.div ((Jf u uh).const_mul 2) (by positivity)).congr_deriv
    simp only [Pi.neg_apply];field_simp [fp.ne'];ring
  · apply HasDerivAt.deriv
    apply (((Jf u uh).neg.mul (hasDerivAt_id' u))).congr_deriv
    simp only [Pi.neg_apply];ring
theorem actual_trace_jet {N J f d:ℝ→ℝ}{u h NDD dd:ℝ}
    (up:0<u)(uh:h<u)(np:0<N u)(fp:0<f u)
    (Jn:∀t>h,HasDerivAt N (J t) t)(Jf:∀t>h,HasDerivAt f (d t) t)
    (Kn:HasDerivAt J NDD u)(Kf:HasDerivAt d dd u):
    deriv (fun t=>gammaTrace N f t r) u=
      (NDD*N u-(J u)^2)/(N u)^2-(dd*f u-(d u)^2)/(2*(f u)^2)-3/u^2:=by
  have ev:(fun t=>gammaTrace N f t r)=ᶠ[𝓝 u](fun t=>J t/N t-d t/(2*f t)+3/t):=by
    filter_upwards [eventually_gt_nhds up,eventually_gt_nhds uh,
      (Jn u uh).continuousAt (Ioi_mem_nhds np),(Jf u uh).continuousAt (Ioi_mem_nhds fp)] with t tu th tn tf
    unfold gammaTrace
    simp [sum5,actual_symbols tu tn tf (Jn t th) (Jf t th),sym]
    ring
  rw [ev.deriv_eq]
  apply HasDerivAt.deriv
  have A:=Kn.div (Jn u uh) np.ne'
  have B:=Kf.div ((Jf u uh).const_mul 2) (by positivity)
  have C:=((hasDerivAt_const u (3:ℝ)).div (hasDerivAt_id' u) up.ne')
  apply ((A.fun_sub B).fun_add C).congr_deriv
  field_simp [np.ne',fp.ne',up.ne'];ring
#print axioms actual_symbols
#print axioms actual_radial_piece
#print axioms actual_trace_jet
end AdS5CFT4.Gauge.SphericalOffshell
