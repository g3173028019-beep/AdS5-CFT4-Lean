import AdS5CFT4.Gauge.MagneticHotHorizon
import AdS5CFT4.Moduli.D3BlackEinstein
/-! # The actual nonlinear anisotropy Einstein row in Schwarzschild gauge
du/dr=n>0 converts proper distance to the coordinate with g_uu=1/U.
The two original Einstein equations then give
 (U Z W² ∂ᵤ log(Z/W))'=B² Z/(2W²).
The equation is derived through the chain rule; it is not membership
data for this areal chart. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.WeakB
open MagneticHot Set Filter Real
open scoped Topology ContDiff
def deformation (Z W:ℝ→ℝ) (v:ℝ):=log (Z v/W v)
def momentum (U Z W:ℝ→ℝ) (u:ℝ):=U u*Z u*(W u)^2*deriv (deformation Z W) u
structure Areal (m:Warp) where
  u:ℝ→ℝ
  U:ℝ→ℝ
  Z:ℝ→ℝ
  W:ℝ→ℝ
  dx:∀r,0<r→HasDerivAt u (m.n r) r
  lapse:∀r,0<r→U (u r)=(m.n r)^2
  long:∀r,0<r→Z (u r)=m.z r
  plane:∀r,0<r→W (u r)=m.w r
  smooth:∀r,0<r→ContDiffAt ℝ 1 U (u r) ∧ ContDiffAt ℝ 2 Z (u r) ∧ ContDiffAt ℝ 2 W (u r)
private theorem jets {m:Warp} {B r:ℝ} (bg:OnShell m B) (M:Areal m) (p:0<r):
    DifferentiableAt ℝ (deformation M.Z M.W) (M.u r) ∧ DifferentiableAt ℝ (momentum M.U M.Z M.W) (M.u r):=by
  obtain ⟨_,z,w⟩:=bg.positive r p;obtain ⟨U,Z,W⟩:=M.smooth r p
  have zw:M.Z (M.u r)/M.W (M.u r)≠0:=by rw [M.long r p,M.plane r p];exact (div_pos z w).ne'
  have ww:M.W (M.u r)≠0:=by rw [M.plane r p];exact w.ne'
  have D:ContDiffAt ℝ 2 (deformation M.Z M.W) (M.u r):=(Z.div W ww).log zw
  have J:ContDiffAt ℝ 1 (deriv (deformation M.Z M.W)) (M.u r):=(D.fderiv_right (by decide)).clm_apply (g:=fun _=>(1:ℝ)) contDiffAt_const
  exact ⟨D.differentiableAt (by decide),((U.differentiableAt (by decide)).mul (Z.differentiableAt (by decide)) |>.mul ((W.differentiableAt (by decide)).pow 2)).mul (J.differentiableAt (by decide))⟩
theorem from_proper {m:Warp} {B r:ℝ} (bg:OnShell m B) (M:Areal m) (p:0<r):momentum M.U M.Z M.W (M.u r)=anis m r:=by
  obtain ⟨n,z,w⟩:=bg.positive r p
  have e:(deformation M.Z M.W ∘ M.u)=ᶠ[𝓝 r] (fun v=>log (shape m v)):=by
    filter_upwards [eventually_gt_nhds p] with t ht;simp [Function.comp_def,deformation,shape,M.long t ht,M.plane t ht]
  have D:=((jets bg M p).1.hasDerivAt.comp r (M.dx r p)).deriv
  have Z:shape m r≠0:=(div_pos z w).ne'
  rw [e.deriv_eq,((shape_jet bg p).log Z).deriv] at D
  unfold momentum;rw [M.lapse r p,M.long r p,M.plane r p]
  unfold shape at D;field_simp [n.ne',z.ne',w.ne'] at D;linear_combination -D
theorem exact_row {m:Warp} {B r:ℝ} (bg:OnShell m B) (M:Areal m) (p:0<r):
    HasDerivAt (momentum M.U M.Z M.W) (B^2*M.Z (M.u r)/(2*(M.W (M.u r))^2)) (M.u r):=by
  obtain ⟨n,z,w⟩:=bg.positive r p
  have E:(momentum M.U M.Z M.W ∘ M.u)=ᶠ[𝓝 r] (anis m):=(eventually_gt_nhds p).mono (fun v hv=>from_proper bg M hv)
  have D:=((jets bg M p).2.hasDerivAt.comp r (M.dx r p)).deriv
  rw [E.deriv_eq,(flux_jets bg p).2.deriv] at D
  apply (jets bg M p).2.hasDerivAt.congr_deriv
  rw [M.long r p,M.plane r p];apply mul_right_cancel₀ (b:=m.n r) n.ne';rw [←D]
  unfold volume4 properMass;field_simp [w.ne'] <;>ring
#print axioms exact_row
end AdS5CFT4.Gauge.MagneticShear.WeakB
