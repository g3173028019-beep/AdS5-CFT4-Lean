import AdS5CFT4.Gauge.ShearSpectralVacuumLog
/-! # Canonical relative UV flux of genuine Euclidean stationary fields
The finite thermal shift is not defined to be the energy infimum. We obtain
it from an original boundary current with its vacuum cross term removed,
then prove the UV limit directly using the finite action. Existence of
global regular thermal fields is a separate issue.
-/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Filter Set MeasureTheory AdS4CFT3.DistantDiskFLM.DiracBessel
open scoped Topology
def relativeFlux (q:ℝ) (v:ℝ→ℝ) (x:ℝ):=q^4*(thermalFlux q v x-vacuumFlux x)
def radialWork (q:ℝ) (v:ℝ→ℝ) (x:ℝ):=(U x+v x)*relativeFlux q v x-q^4*vacuumFlux x*v x
theorem radial_work_d {q:ℝ} {v:ℝ→ℝ} (R:Regular q v) {x:ℝ} (h:0<x):
    HasDerivAt (radialWork q v) (action q v x) x:=by
  have D:HasDerivAt v (deriv v x) x:=(R.trial.1 x h).differentiableAt (Ioi_mem_nhds h) |>.hasDerivAt
  have a:HasDerivAt (relativeFlux q v) (q^4*(wt q x*(U x+v x)-w0 x*U x)) x:=
    ((R.equation x h).sub (vacuumFlux_d h)).const_mul _
  have b:=((vacuumFlux_d h).const_mul (q^4)).mul D
  have c:=(((vacuum_wave h).1.add D).mul a).sub b
  apply c.congr_deriv
  unfold action relativeFlux thermalFlux vacuumFlux Z
  simp only [Pi.add_apply]
  ring
theorem tail_identity {q:ℝ} {v:ℝ→ℝ} (R:Regular q v) (IR:Tendsto (radialWork q v) atTop (𝓝 0))
    {x:ℝ} (h:0<x):(∫t in Ioi x,action q v t)=-radialWork q v x:=by
  have sub:Ioi x⊆Ioi (0:ℝ):=fun _ ht=>h.trans ht
  have i:=R.trial.2.2.mono_set sub
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto (radial_work_d R h).continuousAt.continuousWithinAt
    (fun t ht=>radial_work_d R (h.trans ht)) i IR
theorem tail_cont {f:ℝ→ℝ} (i:IntegrableOn f (Ioi 0)):
    Tendsto (fun x=>∫t in Ioi x,f t) (𝓝[>] (0:ℝ)) (𝓝 (∫t in Ioi (0:ℝ),f t)):=by
  let μ:=volume.restrict (Ioi (0:ℝ))
  have M:∀ᶠ x:ℝ in 𝓝[>] 0,AEStronglyMeasurable ((Ioi x).indicator f) μ:=
    Eventually.of_forall fun x=>i.aestronglyMeasurable.indicator measurableSet_Ioi
  have B:∀ᶠ x:ℝ in 𝓝[>] 0,∀ᵐ t ∂μ,‖(Ioi x).indicator f t‖≤‖f t‖:=by
    filter_upwards with x;filter_upwards with t
    by_cases h:t∈Ioi x <;>simp [h]
  have P:∀ᵐt ∂μ,Tendsto (fun x:ℝ=>(Ioi x).indicator f t) (𝓝[>] 0) (𝓝 (f t)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show 0<t from ht))] with x hx
    rw [indicator_of_mem (show t∈Ioi x from hx)]
  have D:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun t=>‖f t‖) M B i.norm P
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [inter_eq_left.mpr (show Ioi x⊆Ioi (0:ℝ) from fun _ h=>hx.trans h)]
theorem vacuum_flux_scale:
    Tendsto (fun x=>x^2*vacuumFlux x) (𝓝[>] 0) (𝓝 (- (1/2:ℝ))):=by
  have b:Tendsto (fun x=>x*bessel 1 x) (𝓝[>] 0) (𝓝 (1:ℝ)):=by simpa [Gamma_one] using UV_coefficient (ν:=1) (by norm_num)
  have t:=(b.div_const 2).neg
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x (h:0<x)
  unfold vacuumFlux w0 V;field_simp [h.ne'] <;> ring
theorem canonical_limit {q:ℝ} {v:ℝ→ℝ} (R:Regular q v)
    (IR:Tendsto (radialWork q v) atTop (𝓝 0))
    (UV:Tendsto (fun x=>v x/x^2) (𝓝[>] 0) (𝓝 0)):
    Tendsto (relativeFlux q v) (𝓝[>] 0) (𝓝 (-(∫t in Ioi (0:ℝ),action q v t))):=by
  have w:Tendsto (radialWork q v) (𝓝[>] 0) (𝓝 (-(∫t in Ioi (0:ℝ),action q v t))):=by
    apply (tail_cont R.trial.2.2).neg.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx:0<x);rw [tail_identity R IR hx,neg_neg]
  have v0:Tendsto (fun x=>q^4*vacuumFlux x*v x) (𝓝[>] 0) (𝓝 0):=by
    have a:=(vacuum_flux_scale.mul UV).const_mul (q^4)
    simp only [mul_zero] at a;apply a.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
    field_simp [hx.ne'] <;> ring
  have u:Tendsto (fun x=>U x+v x) (𝓝[>] 0) (𝓝 1):=by simpa using UV_vacuum.1.add R.trial.2.1
  have a:=((w.add v0).div u one_ne_zero)
  simp only [add_zero,div_one] at a;apply a.congr'
  filter_upwards [u.eventually_ne one_ne_zero] with x hx
  unfold radialWork
  change ((U x+v x)*relativeFlux q v x-q^4*vacuumFlux x*v x+q^4*vacuumFlux x*v x)/(U x+v x)=relativeFlux q v x
  rw [sub_add_cancel]
  field_simp [hx] <;> ring
theorem renormalized_uv_flux {v:ℝ→ℝ→ℝ} (modes:∀ᶠ q in atTop,Regular q (v q))
    (IR:∀ᶠ q in atTop,Tendsto (radialWork q (v q)) atTop (𝓝 0))
    (UV:∀ᶠ q in atTop,Tendsto (fun x=>v q x/x^2) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun q=> -limUnder (𝓝[>] (0:ℝ)) (relativeFlux q (v q))) atTop (𝓝 (6/5)):=by
  apply (actual_mode_high_frequency modes).congr'
  filter_upwards [modes,IR,UV] with q R h U
  rw [(canonical_limit R h U).limUnder_eq,neg_neg]
#print axioms canonical_limit
#print axioms renormalized_uv_flux
end AdS5CFT4.Gauge.ShearSpectral

