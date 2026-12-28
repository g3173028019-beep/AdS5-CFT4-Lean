import AdS5CFT4.Protected.JanusDilatonProper
import AdS5CFT4.Protected.JanusDilatonEquations

/-! Actual complete proper-coordinate subcritical solution. The
positive proper primitive is globally invertible; its continuous
inverse is differentiated by the genuine local inverse theorem,
so both sides satisfy the original coordinate Einstein and
dilaton equations. The two asymptotic source values and finite
jump come from the separately integrated scalar primitive. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus.Branch
open Real Set Filter
open scoped Topology
def inv(B:Branch)(u:ℝ):ℝ:=Classical.choose (B.proper_surj u)
lemma inv_spec(B:Branch)(u:ℝ):B.inv u∈B.domain∧B.proper (B.inv u)=u:=Classical.choose_spec (B.proper_surj u)
theorem inverse_cont(B:Branch)(u:ℝ):ContinuousAt B.inv u:=by
  have x:=B.inv_spec u
  let M:=B.proper_strict
  apply tendsto_order.2
  constructor
  · intro b hb
    let c:ℝ:=(max b (-B.radius)+B.inv u)/2
    have H:max b (-B.radius)<B.inv u:=max_lt_iff.mpr ⟨hb,x.1.1⟩
    have hc:c∈B.domain:=by
      dsimp [c,domain];constructor <;>linarith [le_max_right b (-B.radius),x.1.1,x.1.2]
    have cu:c<B.inv u:=by dsimp [c];linarith
    have bc:b<c:=by dsimp [c];linarith [le_max_left b (-B.radius)]
    have lc:B.proper c<u:=by rw [←x.2]; exact M hc x.1 cu
    filter_upwards [eventually_gt_nhds lc] with v hv
    have y:=B.inv_spec v
    have cb:c<B.inv v:=(M.lt_iff_lt hc y.1).mp (by rw [y.2];exact hv)
    exact bc.trans cb
  · intro b hb
    let c:ℝ:=(min b B.radius+B.inv u)/2
    have H:B.inv u<min b B.radius:=lt_min hb x.1.2
    have hc:c∈B.domain:=by
      dsimp [c,domain];constructor <;>linarith [min_le_right b B.radius,x.1.1,x.1.2]
    have uc:B.inv u<c:=by dsimp [c];linarith
    have cb:c<b:=by dsimp [c];linarith [min_le_left b B.radius]
    have rc:u<B.proper c:=by rw [←x.2];exact M x.1 hc uc
    filter_upwards [eventually_lt_nhds rc] with v hv
    have y:=B.inv_spec v
    have vc:B.inv v<c:=(M.lt_iff_lt y.1 hc).mp (by rw [y.2];exact hv)
    exact vc.trans cb
theorem inverse_jet(B:Branch)(u:ℝ):HasDerivAt B.inv (B.rate (B.inv u)) u:=by
  have x:=B.inv_spec u
  have H:∀ᶠ v in 𝓝 u,B.proper (B.inv v)=v:=Filter.Eventually.of_forall (fun v=>(B.inv_spec v).2)
  rw [←B.reciprocal_rate]
  exact HasDerivAt.of_local_left_inverse (B.inverse_cont u) (B.proper_jet x.1) (B.lapse_pos x.1).ne' H
def A(B:Branch)(u:ℝ):ℝ:=B.warp (B.inv u)
def phi(B:Branch)(u:ℝ):ℝ:=B.scalar (B.inv u)
def Ap(B:Branch)(u:ℝ):ℝ:=B.speedA (B.inv u)
def pp(B:Branch)(u:ℝ):ℝ:=B.speedP (B.inv u)
theorem A_jet(B:Branch)(u:ℝ):HasDerivAt B.A (B.Ap u) u:=by
  have x:=(B.inv_spec u).1
  apply ((B.warp_jet x).comp u (B.inverse_jet u)).congr_deriv
  rw [←(B.warp_jet x).deriv]
  exact B.actual_first_speed x
theorem phi_jet(B:Branch)(u:ℝ):HasDerivAt B.phi (B.pp u) u:=by
  have x:=(B.inv_spec u).1
  apply ((B.scalar_jet (B.inner_to_closed x)).comp u (B.inverse_jet u)).congr_deriv
  exact B.scalar_speed x
theorem A_second(B:Branch)(u:ℝ):
    HasDerivAt B.Ap (exp (-2*B.A u)-(B.pp u)^2/6) u:=by
  have x:=(B.inv_spec u).1
  apply ((B.speedA_jet x).comp u (B.inverse_jet u)).congr_deriv
  rw [←(B.speedA_jet x).deriv, B.actual_second_speed x]
  unfold A pp
  rw [B.exp_warp x]
theorem phi_second(B:Branch)(u:ℝ):
    HasDerivAt B.pp (-4*B.Ap u*B.pp u) u:=by
  apply ((B.speedP_jet (B.inv u)).comp u (B.inverse_jet u)).congr_deriv
  have E:=B.original_scalar_eq (B.inv u)
  rw [(B.speedP_jet (B.inv u)).deriv] at E
  unfold Ap pp
  linarith
theorem genuine_subcritical_Einstein(B:Branch)(u z:ℝ)(hz:0<z):
   ∀a c:I,ricci B.A u z a c+4*metric (B.A u) z a c=
       if a=AdS5CFT4.Moduli.RGWall.Ix.r∧c=AdS5CFT4.Moduli.RGWall.Ix.r then (B.pp u)^2/2 else 0:=by
  have H:∀ᶠ t in 𝓝 u,HasDerivAt B.A (B.Ap t) t:=Filter.Eventually.of_forall B.A_jet
  rw [true_Einstein H (B.A_jet u) (B.A_second u) hz]
  constructor
  · unfold A Ap pp
    rw [B.exp_warp (B.inv_spec u).1]
    exact B.constraint (B.inv_spec u).1
  · rfl
theorem genuine_subcritical_scalar(B:Branch)(u z:ℝ)(hz:0<z):
    scalarLap B.A B.phi u z=0:=by
  rw [actual_scalar_lap (B.A_jet u) hz]
  rw [show deriv B.phi=B.pp from funext (fun t=>(B.phi_jet t).deriv)]
  rw [(B.phi_second u).deriv]
  ring
theorem inverse_plus(B:Branch):Tendsto B.inv atTop (𝓝 B.radius):=by
  apply tendsto_order.2
  constructor
  · intro x hx
    let c:ℝ:=(max x (-B.radius)+B.radius)/2
    have H:max x (-B.radius)<B.radius:=max_lt_iff.mpr ⟨hx,by linarith [B.radius_pos]⟩
    have hc:c∈B.domain:=by
      dsimp [c,domain];constructor <;>linarith [le_max_right x (-B.radius),B.radius_pos]
    have xc:x<c:=by dsimp [c];linarith [le_max_left x (-B.radius)]
    filter_upwards [eventually_gt_atTop (B.proper c)] with u hu
    have y:=B.inv_spec u
    exact xc.trans ((B.proper_strict.lt_iff_lt hc y.1).mp (by rw [y.2];exact hu))
  · intro x hx
    exact Filter.Eventually.of_forall (fun u=>(B.inv_spec u).1.2.trans hx)
theorem inverse_minus(B:Branch):Tendsto B.inv atBot (𝓝 (-B.radius)):=by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Filter.Eventually.of_forall (fun u=>hx.trans (B.inv_spec u).1.1)
  · intro x hx
    let c:ℝ:=(min x B.radius-B.radius)/2
    have H:-B.radius<min x B.radius:=lt_min hx (by linarith [B.radius_pos])
    have hc:c∈B.domain:=by
      dsimp [c,domain];constructor <;>linarith [min_le_right x B.radius,B.radius_pos]
    have cx:c<x:=by dsimp [c];linarith [min_le_left x B.radius]
    filter_upwards [eventually_lt_atBot (B.proper c)] with u hu
    have y:=B.inv_spec u
    exact ((B.proper_strict.lt_iff_lt y.1 hc).mp (by rw [y.2];exact hu)).trans cx
theorem end_sources(B:Branch):
    Tendsto B.phi atTop (𝓝 (B.scalar B.radius))∧
    Tendsto B.phi atBot (𝓝 (B.scalar (-B.radius))):=by
  have rp:=B.radius_pos
  exact ⟨((B.scalar_jet ⟨by linarith,le_rfl⟩).continuousAt.tendsto).comp B.inverse_plus,
    ((B.scalar_jet ⟨le_rfl,by linarith⟩).continuousAt.tendsto).comp B.inverse_minus⟩
lemma speed_at_end(B:Branch):B.speedA B.radius=1∧B.speedA (-B.radius)= -1:=by
  have Y:B.y B.radius=0:=by unfold y;rw [B.radius_sq];ring
  have Z:B.y (-B.radius)=0:=by unfold y;rw [neg_sq,B.radius_sq];ring
  have E:quotient B.y0 0=1/B.y0:=by
    unfold quotient rootParam
    field_simp [B.y0_pos.ne']
    ring
  have P:sqrt (1/B.y0)=1/B.radius:=by rw [sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one,radius]
  unfold speedA Q
  rw [Y,Z,E,P]
  field_simp [B.radius_pos.ne']
  norm_num
theorem asymptotic_AdS_slopes(B:Branch):
    Tendsto B.Ap atTop (𝓝 1)∧Tendsto B.Ap atBot (𝓝 (-1)):=by
  have C:Continuous B.speedA:=continuous_id.mul (continuous_sqrt.comp B.Q_cont)
  obtain ⟨a,b⟩:=B.speed_at_end
  constructor
  · rw [←a];exact C.continuousAt.tendsto.comp B.inverse_plus
  · rw [←b];exact C.continuousAt.tendsto.comp B.inverse_minus
#print axioms genuine_subcritical_Einstein
#print axioms genuine_subcritical_scalar
#print axioms end_sources
#print axioms asymptotic_AdS_slopes
end AdS5CFT4.Protected.DilatonJanus.Branch
