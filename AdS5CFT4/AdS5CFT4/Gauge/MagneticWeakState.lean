import AdS5CFT4.Gauge.MagneticWeakLogChart
/-! # Endpoint-complete log-radius description of a genuine hot magnetic state
The ordinary horizon, asymptotic AdS frame and coverage by an areal chart
are actual geometric inputs. No source profile, anisotropy ODE, thermal
coefficient, falloff in B or putative solution is specified as state data. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.WeakB
open MagneticHot Set Filter Real
open scoped Topology
structure State (H B:ℝ) where
  m:Warp
  bg:OnShell m B
  hor:Horizon m
  uv:UV m
  M:Areal m
  loc:ℝ→ℝ
  covered:∀t,0<t→0<loc t ∧ M.u (loc t)=radius H t
  origin:loc 0=0
  locCont:ContinuousOn loc (Ici 0)
  infinity:Tendsto loc atTop atTop
def C {H B:ℝ} (S:State H B) (t:ℝ):=radius H t*S.m.z (S.loc t)/(S.m.w (S.loc t))^2
def A {H B:ℝ} (S:State H B) (t:ℝ):=(S.m.n (S.loc t))^2*S.m.z (S.loc t)*(S.m.w (S.loc t))^2/radius H t
def Q {H B:ℝ} (S:State H B) (t:ℝ):=anis S.m (S.loc t)/4
def Y {H B:ℝ} (S:State H B) (t:ℝ):=log (shape S.m (S.loc t))
def yIR {H B:ℝ} (S:State H B):=log (shape S.m 0)
def yUV {H B:ℝ} (S:State H B):=log (S.uv.z/S.uv.w)
theorem Cpos {H B:ℝ} (S:State H B) (h:0<H) (t:ℝ) (p:0≤t):0<C S t:=by
  rcases p.eq_or_lt with e|e
  · subst t;unfold C;rw [S.origin];exact div_pos (mul_pos (mul_pos h (exp_pos _)) S.hor.positive.1) (sq_pos_of_pos S.hor.positive.2.1)
  · obtain ⟨_,z,w⟩:=S.bg.positive _ (S.covered t e).1
    exact div_pos (mul_pos (mul_pos h (exp_pos _)) z) (sq_pos_of_pos w)
theorem Apos {H B:ℝ} (S:State H B) (h:0<H) {t:ℝ} (p:0<t):0<A S t:=by
  obtain ⟨n,z,w⟩:=S.bg.positive _ (S.covered t p).1
  exact div_pos (mul_pos (mul_pos (sq_pos_of_pos n) z) (sq_pos_of_pos w)) (mul_pos h (exp_pos _))
private theorem zw {H B:ℝ} (S:State H B) {t:ℝ} (p:0≤t):
    ContinuousAt S.m.z (S.loc t) ∧ ContinuousAt S.m.w (S.loc t) ∧ 0<S.m.z (S.loc t) ∧ 0<S.m.w (S.loc t):=by
  rcases p.eq_or_lt with e|e
  · subst t;rw [S.origin];exact ⟨S.hor.regular.2.1.continuousAt,S.hor.regular.2.2.continuousAt,S.hor.positive.1,S.hor.positive.2.1⟩
  · obtain ⟨_,z,w⟩:=S.bg.jets _ (S.covered t e).1;obtain ⟨_,Z,W⟩:=S.bg.positive _ (S.covered t e).1;exact ⟨z.continuousAt,w.continuousAt,Z,W⟩
theorem Ccont {H B:ℝ} (S:State H B):ContinuousOn (C S) (Ici 0):=by
  intro t p;obtain ⟨Z,W,_,w⟩:=zw S p
  exact ((radiusD H t).continuousAt.continuousWithinAt.mul (Z.comp_continuousWithinAt (S.locCont t p))).div
    ((W.comp_continuousWithinAt (S.locCont t p)).pow 2) (pow_ne_zero _ w.ne')
theorem Ycont {H B:ℝ} (S:State H B):ContinuousOn (Y S) (Ici 0):=by
  intro t p;obtain ⟨Z,W,z,w⟩:=zw S p
  exact (((Z.comp_continuousWithinAt (S.locCont t p)).div (W.comp_continuousWithinAt (S.locCont t p)) w.ne').log (div_pos z w).ne')
theorem Yhor {H B:ℝ} (S:State H B):Y S 0=yIR S:=by simp [Y,yIR,S.origin]
theorem Ytop {H B:ℝ} (S:State H B):Tendsto (Y S) atTop (𝓝 (yUV S)):=by
  have F: Tendsto (shape S.m) atTop (𝓝 (S.uv.z/S.uv.w)):=by
    apply (S.uv.longitudinal.div S.uv.transverse S.uv.wpos.ne').congr'
    filter_upwards with r;change (S.m.z r/exp r)/(S.m.w r/exp r)=S.m.z r/S.m.w r;field_simp [(exp_pos _).ne']
  exact (Real.continuousAt_log (div_pos S.uv.zpos S.uv.wpos).ne').tendsto.comp (F.comp S.infinity)
theorem Qzero {H B:ℝ} (S:State H B):Q S 0=0:=by simp [Q,S.origin,anis,S.hor.zero]
theorem enter {H B t:ℝ} (S:State H B) (p:0<t):
    C S t=source H S.M.Z S.M.W t ∧ A S t=factor H S.M.U S.M.Z S.M.W t ∧
    Q S t=charge H S.M.U S.M.Z S.M.W t ∧ Y S t=logWarp H S.M.Z S.M.W t:=by
  obtain ⟨pr,h⟩:=S.covered t p;unfold C source A factor Q charge Y logWarp deformation shape;dsimp only;rw [←h,S.M.lapse _ pr,S.M.long _ pr,S.M.plane _ pr,from_proper S.bg S.M pr];exact ⟨rfl,rfl,rfl,rfl⟩
theorem QD {H B t:ℝ} (S:State H B) (p:0<t):HasDerivAt (Q S) (B^2*C S t/32) t:=by
  obtain ⟨r,h⟩:=S.covered t p;rw [(enter S p).1]
  exact (original S.bg S.M r h).congr_of_eventuallyEq ((eventually_gt_nhds p).mono (fun v pv=>(enter S pv).2.2.1))
theorem Qcont {H B:ℝ} (S:State H B):ContinuousOn (Q S) (Ici 0):=by
  intro t ht;change 0≤t at ht;rcases ht.eq_or_lt with e|p
  · subst t;have v:ContinuousAt (anis S.m) (S.loc 0):=by rw [S.origin];exact (horizon_continuity S.hor).2
    exact (v.comp_continuousWithinAt (S.locCont 0 (show (0:ℝ)≤0 from le_rfl))).div_const _
  · exact (QD S p).continuousAt.continuousWithinAt
theorem YD {H B t:ℝ} (S:State H B) (h:0<H) (p:0<t):
    HasDerivAt (Y S) (Q S t/A S t) t:=by
  obtain ⟨pr,l⟩:=S.covered t p;obtain ⟨_,Z,W⟩:=S.M.smooth _ pr
  have z:S.M.Z (S.M.u (S.loc t))≠0:=by rw [S.M.long _ pr];exact (S.bg.positive _ pr).2.1.ne'
  have w:S.M.W (S.M.u (S.loc t))≠0:=by rw [S.M.plane _ pr];exact (S.bg.positive _ pr).2.2.ne'
  have D:DifferentiableAt ℝ (deformation S.M.Z S.M.W) (radius H t):=by
    rw [←l];exact (((Z.differentiableAt (by decide)).div (W.differentiableAt (by decide)) w).log (div_ne_zero z w))
  have q:=charge_eq (t:=t) h S.M.U S.M.Z S.M.W D
  have d:HasDerivAt (logWarp H S.M.Z S.M.W) (deriv (logWarp H S.M.Z S.M.W) t) t:=((D.hasDerivAt.comp t (radiusD H t)).differentiableAt).hasDerivAt
  apply (d.congr_deriv ?_).congr_of_eventuallyEq ((eventually_gt_nhds p).mono (fun v pv=>(enter S pv).2.2.2))
  have N:factor H S.M.U S.M.Z S.M.W t≠0:=(enter S p).2.1 ▸ (Apos S h p).ne'
  rw [(enter S p).2.2.1,(enter S p).2.1,q];field_simp [N]
#print axioms QD
#print axioms YD
end AdS5CFT4.Gauge.MagneticShear.WeakB
