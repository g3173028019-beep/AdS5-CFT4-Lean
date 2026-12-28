import AdS5CFT4.Gauge.MagneticShearRicci
import AdS5CFT4.Gauge.MagneticHotPolarization
/-! # The spacetime derivatives in the original Rˣ_y equation
All connection derivative slots here are ordinary coordinate derivatives of
the actual five-metric connection. The two homogeneous Einstein polarizations
reduce to the appropriate weighted wave equation in the *same* geometry. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open MagneticHot Real Filter
open scoped Topology

def point (c:Channel) (m:Warp) (H:ℝ→ℝ→ℝ) (t r:ℝ):Jet where
  n:=m.n r;w:=m.w r;p:=third c m r;q:=fibre c m r;H:=H t r
  nr:=deriv m.n r;wr:=deriv m.w r;pr:=deriv (third c m) r;qr:=deriv (fibre c m) r
  v:=deriv (fun s=>H s r) t;r:=deriv (H t) r
def dConnection (c:Channel) (m:Warp) (H:ℝ→ℝ→ℝ) (t r:ℝ) (a i j l:J):ℝ:=
  if a=rad then deriv (fun s=>conn (point c m H t s) i j l) r
  else if a=time then deriv (fun s=>conn (point c m H s r) i j l) t else 0
theorem nondeg {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel) (H:ℝ→ℝ→ℝ) (t:ℝ):
    let d:=point c m H t r
    d.n≠0 ∧ d.w≠0 ∧ d.p≠0 ∧ d.q≠0:=by
  obtain ⟨n,z,w⟩:=bg.positive r pr
  cases c <;>simp [point,third,fibre,n.ne',w.ne',z.ne']
lemma f2 {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel):ContDiffAt ℝ 2 (fibre c m) r:=by
  cases c;exact (bg.jets r pr).2.1;exact (bg.jets r pr).2.2
lemma d2 {f:ℝ→ℝ} {r:ℝ} (h:ContDiffAt ℝ 2 f r):DifferentiableAt ℝ (deriv f) r:=by
  have d:ContDiffAt ℝ 1 (deriv f) r:=(h.fderiv_right (by decide)).clm_apply (g:=fun _=>(1:ℝ)) contDiffAt_const
  exact d.differentiableAt (by decide)
private lemma radial_delta {f g:ℝ→ℝ} {r:ℝ} (q:ContDiffAt ℝ 2 f r) (u:ContDiffAt ℝ 2 g r):
    deriv (fun x=> -(f x)*(2*g x*deriv f x+deriv g x*f x)/2) r-
    g r*deriv (fun x=> -(f x)*deriv f x) r=
    -2*f r*deriv f r*deriv g r-f r^2*deriv (deriv g) r/2:=by
  have Q:=(q.differentiableAt (by decide)).hasDerivAt;have U:=(u.differentiableAt (by decide)).hasDerivAt
  have P:=(d2 q).hasDerivAt;have V:=(d2 u).hasDerivAt
  rw [((Q.fun_neg.fun_mul (((U.const_mul 2).fun_mul P).fun_add (V.fun_mul Q))).div_const 2).deriv,(Q.fun_neg.fun_mul P).deriv];ring

theorem coordinate_rows {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel) (H:ℝ→ℝ→ℝ) (t:ℝ)
    (UR:ContDiffAt ℝ 2 (H t) r) (UT:ContDiffAt ℝ 2 (fun s=>H s r) t):
    let d:=point c m H t r
    derivativeTerm d (dConnection c m H t r)=
      d.q^2*deriv (deriv (fun s=>H s r)) t/(2*d.n^2)-2*d.q*d.qr*d.r-d.q^2*deriv (deriv (H t)) r/2:=by
  let E:=fun s=>point c m H t s;let T:=fun s=>point c m H s r
  have Cr (i j:J):(fun s=>conn (E s) i j none)=ᶠ[𝓝 r] fun s=>Y (E s) i j:=by
    filter_upwards [eventually_gt_nhds pr] with s hs;obtain ⟨n,w,p,q⟩:=nondeg bg hs c H t
    exact (connection_pairs n w p q _ _).1
  have Ct (i j:J):(fun s=>conn (T s) i j none)=fun s=>Y (T s) i j:=by
    funext s;obtain ⟨n,w,p,q⟩:=nondeg bg pr c H s;exact (connection_pairs n w p q _ _).1
  have dR:deriv (fun s=>conn (E s) rad shear none) r-H t r*deriv (fun s=>conn (E s) rad none none) r=
      -2*fibre c m r*deriv (fibre c m) r*deriv (H t) r-(fibre c m r)^2*deriv (deriv (H t)) r/2:=by
    rw [(Cr rad shear).deriv_eq,(Cr rad none).deriv_eq]
    exact radial_delta (f2 bg pr c) UR
  have dT:deriv (fun s=>conn (T s) time shear none) t-H t r*deriv (fun s=>conn (T s) time none none) t=
      (fibre c m r)^2*deriv (deriv (fun s=>H s r)) t/(2*(m.n r)^2):=by
    rw [Ct time shear,Ct time none]
    change deriv (fun s=>deriv (fun v=>H v r) s*(fibre c m r)^2/(2*(m.n r)^2)) t-H t r*deriv (fun _:ℝ=>(0:ℝ)) t=_
    rw [(((d2 UT).hasDerivAt.mul_const _).div_const _).deriv];simp;ring
  change derivativeTerm (E r) _=_
  have expr:derivativeTerm (E r) (dConnection c m H t r)=
    (deriv (fun s=>conn (T s) time shear none) t-H t r*deriv (fun s=>conn (T s) time none none) t)+
    (deriv (fun s=>conn (E s) rad shear none) r-H t r*deriv (fun s=>conn (E s) rad none none) r):=by
    simp [derivativeTerm,dConnection,E,T,point,rad,time,Fintype.sum_option,Fin.sum_univ_four];ring
  rw [expr,dT,dR];dsimp [point];ring

def wave (d:Jet) (v2 r2:ℝ):=v2/d.n^2-r2-(d.nr/d.n+3*d.qr/d.q+d.pr/d.p-d.wr/d.w)*d.r
theorem physical_Ricci {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (c:Channel) (H:ℝ→ℝ→ℝ) (t:ℝ)
    (UR:ContDiffAt ℝ 2 (H t) r) (UT:ContDiffAt ℝ 2 (fun s=>H s r) t):
    let d:=point c m H t r
    originalRicci d (dConnection c m H t r)=d.q^2/(2*d.w^2)*
      wave d (deriv (deriv (fun s=>H s r)) t) (deriv (deriv (H t)) r):=by
  intro d;obtain ⟨n,w,p,q⟩:=nondeg bg pr c H t
  rw [original_row n w p q,coordinate_rows bg pr c H t UR UT]
  unfold wave traceR;change _=d.q^2/(2*d.w^2)*(_/d.n^2-_-(_)*d.r)
  change (d.q^2*_/(2*d.n^2)-2*d.q*d.qr*d.r-d.q^2*_/2-(d.nr/d.n+d.wr/d.w+d.pr/d.p+d.qr/d.q)*d.q^2*d.r/2+d.r*d.q^2*(d.wr/d.w+d.qr/d.q))/d.w^2=_
  have N:d.n≠0:=n;have W:d.w≠0:=w;have P:d.p≠0:=p;have Q:d.q≠0:=q
  field_simp [N,W,P,Q] <;>ring
#print axioms coordinate_rows
#print axioms physical_Ricci
end AdS5CFT4.Gauge.MagneticShear
