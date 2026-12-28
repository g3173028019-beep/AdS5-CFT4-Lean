import AdS5CFT4.Gauge.JanusTTTrapping
import AdS5CFT4.Protected.JanusDilatonSolution
/-! Physical branch binding: use the already proven proper-coordinate
Einstein-dilaton solution and genuine inverse radial chart. The compact
test is a physical field, not an imposed trial in a fitted potential. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTT
open AdS5CFT4.Protected.DilatonJanus AdS5CFT4.Gauge.JanusTau Real Filter Set
open scoped Topology
lemma actual_A_at_x(B:Branch){x:ℝ}(hx:x∈B.domain):B.A (B.proper x)=B.warp x:=by
  unfold Branch.A
  have H:=B.inv_spec (B.proper x)
  rw [B.proper_strict.injOn H.1 hx H.2]
theorem actual_branch_radial(B:Branch)(h Z:ℝ→ℝ)(e t r m2:ℝ)(rp:0<r)(he:e≠0)
    (hh:Differentiable ℝ h)(hZ:Differentiable ℝ Z)
    (h₂:DifferentiableAt ℝ (deriv h) t)(Z₂:DifferentiableAt ℝ (deriv Z) r)
    (slice:r^2*deriv (deriv Z) r-2*r*deriv Z r=m2*Z r)(hn:Z r≠0):
    (let F:=sheared B.A (separated h Z) e;
      fiberRicci B.A F t r 1/fib F t r 1=fiberRicci B.A F t r 2/fib F t r 2) ↔
      deriv (radialFlux B.A h) t+m2*properWeight B.A t*h t=0:=by
  have H:deriv B.A=B.Ap:=funext (fun u=>(B.A_jet u).deriv)
  exact original_radial_equation B.A h Z e t r m2 rp he
    (fun u=>(B.A_jet u).differentiableAt) (by rw [H];exact (B.A_second t).differentiableAt)
    hh hZ h₂ Z₂ slice hn
theorem actual_branch_no_zero(B:Branch)(h Z:ℝ→ℝ)(e r:ℝ)(rp:0<r)(he:e≠0)
    (hh:Differentiable ℝ h)(hZ:Differentiable ℝ Z)
    (h₂:Differentiable ℝ (deriv h))(Z₂:DifferentiableAt ℝ (deriv Z) r)
    (slice:r^2*deriv (deriv Z) r-2*r*deriv Z r=0)(hn:Z r≠0)
    (eqn:∀t,let F:=sheared B.A (separated h Z) e;
      fiberRicci B.A F t r 1/fib F t r 1=fiberRicci B.A F t r 2/fib F t r 2)
    (left:Tendsto h atBot (𝓝 0))(right:Tendsto h atTop (𝓝 0)):
    h=0:=by
  apply no_double_source_zero_mode B.A h (fun u=>(B.A_jet u).differentiableAt) hh h₂ _ left right
  intro t
  have H:deriv (radialFlux B.A h) t+0*properWeight B.A t*h t=0:=
    (actual_branch_radial B h Z e t r 0 rp he hh hZ (h₂ t) Z₂ (by simpa using slice) hn).1 (eqn t)
  simpa using H
def physicalTrial(B:Branch)(u:ℝ):ℝ:=trial (B.inv u/B.radius)
theorem trial_pullback {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:|v|<1):
    physicalTrial (positiveBranch t ht hu) ((positiveBranch t ht hu).proper (sqrt t*v))=trial v:=by
  let B:=positiveBranch t ht hu
  have H: sqrt t*v∈B.domain:=(chart_geometry ht hu hv).1
  have I:=B.inv_spec (B.proper (sqrt t*v))
  change physicalTrial B (B.proper (sqrt t*v))=trial v
  unfold physicalTrial
  rw [B.proper_strict.injOn I.1 H I.2]
  have r:B.radius=sqrt t:=rfl
  rw [r]
  congr 1
  field_simp [(sqrt_pos.2 (show 0<t by linarith)).ne']
theorem trial_physical_deriv(B:Branch)(u:ℝ):
    DifferentiableAt ℝ (physicalTrial B) u:=by
  exact (trial_actual_jet (v:=B.inv u/B.radius)).differentiableAt.comp u ((B.inverse_jet u).div_const B.radius).differentiableAt
theorem physicalTrial_zero_sources(B:Branch):
    Tendsto (physicalTrial B) atBot (𝓝 0) ∧ Tendsto (physicalTrial B) atTop (𝓝 0):=by
  have L:Tendsto (fun u=>B.inv u/B.radius) atBot (𝓝 ((-B.radius)/B.radius)):=B.inverse_minus.div_const _
  have R:Tendsto (fun u=>B.inv u/B.radius) atTop (𝓝 (B.radius/B.radius)):=B.inverse_plus.div_const _
  rw [neg_div_self B.radius_pos.ne'] at L
  rw [div_self B.radius_pos.ne'] at R
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [L (Iio_mem_nhds (by norm_num: (-1:ℝ)< -1/2))] with u hu
    change B.inv u/B.radius< -1/2 at hu
    have V:1/2≤|B.inv u/B.radius|:=by
      rw [abs_of_neg (show B.inv u/B.radius<0 by linarith)];linarith
    exact trial_supported V |>.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [R (Ioi_mem_nhds (by norm_num: (1/2:ℝ)<1))] with u hu
    change (1/2:ℝ)<B.inv u/B.radius at hu
    have V:1/2≤|B.inv u/B.radius|:=by
      rw [abs_of_pos (show 0<B.inv u/B.radius by linarith)];linarith
    exact trial_supported V |>.symm
theorem physical_interior_density {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:|v|<1/2):
    let B:=positiveBranch t ht hu
    let u:=B.proper (sqrt t*v)
    let J:=sqrt t*B.lapse (sqrt t*v)
    pChart t v*(bumpD v)^2=J*(exp (4*B.A u)*(deriv (physicalTrial B) u)^2) ∧
    mChart t v*(bump v)^2=J*exp (2*B.A u)*(physicalTrial B u)^2:=by
  dsimp only
  let B:=positiveBranch t ht hu
  have V:|v|<1:=hv.trans (by norm_num)
  have P:=chart_pullback ht hu V (physicalTrial B) (trial_physical_deriv B _)
  have H:(fun w=>physicalTrial B (B.proper (sqrt t*w)))=ᶠ[𝓝 v]trial:=by
    have C:ContinuousAt (fun w:ℝ=>|w|) v:=continuous_abs.continuousAt
    filter_upwards [C (Iio_mem_nhds V)] with w hw
    exact trial_pullback ht hu hw
  dsimp only at P
  rw [H.deriv_eq,(trial_inner hv).deriv] at P
  have x:sqrt t*v∈B.domain:=(chart_geometry ht hu V).1
  change pChart t v*(bumpD v)^2=(sqrt t*B.lapse (sqrt t*v))*(exp (4*B.A (B.proper (sqrt t*v)))*(deriv (physicalTrial B) (B.proper (sqrt t*v)))^2) ∧ mChart t v*(bump v)^2=(sqrt t*B.lapse (sqrt t*v))*exp (2*B.A (B.proper (sqrt t*v)))*(physicalTrial B (B.proper (sqrt t*v)))^2
  rw [actual_A_at_x B x]
  obtain ⟨_,E,M⟩:=P
  refine ⟨E,?_⟩
  rw [show physicalTrial B (B.proper (sqrt t*v))=trial v from trial_pullback ht hu V] at M ⊢
  rw [show trial v=bump v from if_pos hv] at M ⊢
  exact M
#print axioms actual_branch_radial
#print axioms actual_branch_no_zero
#print axioms physicalTrial_zero_sources
#print axioms physical_interior_density
end AdS5CFT4.Gauge.JanusTT
