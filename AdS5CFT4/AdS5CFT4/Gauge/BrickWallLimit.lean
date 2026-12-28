import AdS5CFT4.Gauge.BrickWallPowerIntegral
/-! Actual cutoff-integral asymptotic. For every fixed positive
outer radius and continuous numerator, both sides of the
limit are proven using integrable positive-radius intervals,
not formal interchange of divergent integrals. -/
noncomputable section
namespace AdS5CFT4.Gauge.BrickWall
open Real MeasureTheory Set Filter Metric
open scoped Topology
def scaledIntegral(m:ℕ)(f:ℝ→ℝ)(b s:ℝ):ℝ:=
    s^m*(∫u in s..b,wallDensity m f u)
theorem lower_limit(m:ℕ)(hm:0<m){f:ℝ→ℝ}(hf:Continuous f){b:ℝ}(hb:0<b)
    {x:ℝ}(hx:x<f 0/(m:ℝ)):
    ∀ᶠ s in 𝓝[>] (0:ℝ),x<scaledIntegral m f b s:=by
  have M:0<(m:ℝ):=by positivity
  obtain ⟨v,hxv,hvf⟩:=exists_between hx
  let c:ℝ:=v*m
  have C:c<f 0:=(lt_div_iff₀ M).mp hvf
  have E:c/(m:ℝ)=v:=by unfold c;field_simp
  have H:∀ᶠ u in 𝓝 (0:ℝ),c<f u:=continuousAt_const.eventually_lt hf.continuousAt C
  obtain ⟨r,rp,R⟩:=Metric.eventually_nhds_iff_ball.mp H
  let d:=min (r/2) (b/2)
  have dp:0<d:=lt_min (by positivity) (by positivity)
  have dr:d<r:=by have h:min (r/2) (b/2)≤r/2:=min_le_left _ _;change d≤r/2 at h;linarith
  have db:d≤b:=by have h:min (r/2) (b/2)≤b/2:=min_le_right _ _;change d≤b/2 at h;linarith
  let g:ℝ→ℝ:=fun s=>c/(m:ℝ)*(1-s^m/d^m)+s^m*(∫u in d..b,wallDensity m f u)
  have gc:Continuous g:=by unfold g;fun_prop
  have g0:g 0=v:=by simp [g,zero_pow hm.ne',E]
  have J:∀ᶠ s in 𝓝 (0:ℝ),x<g s:=continuousAt_const.eventually_lt gc.continuousAt (by rw [g0];exact hxv)
  have Hd:∀ᶠ s in 𝓝[>] (0:ℝ),s<d:=
    (show ∀ᶠ s in 𝓝 (0:ℝ),s<d from Iio_mem_nhds dp).filter_mono nhdsWithin_le_nhds
  filter_upwards [J.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,Hd] with s hxs (hs:0<s) hsd
  have D:∀u∈Icc s d,c≤f u:=by
    intro u hu
    apply (R _ _).le
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (le_trans hs.le hu.1)]
    exact lt_of_le_of_lt hu.2 dr
  exact lt_of_lt_of_le hxs (scaled_comparison m hm hf hs hsd.le db D)
theorem scale_neg(m:ℕ)(f:ℝ→ℝ)(b s:ℝ):scaledIntegral m (fun u=> -f u) b s= -scaledIntegral m f b s:=by
  unfold scaledIntegral
  have E:wallDensity m (fun u=> -f u)=fun u=> -wallDensity m f u:=by funext u;unfold wallDensity;ring
  rw [E,intervalIntegral.integral_neg]
  ring
theorem actual_scaled_integral(m:ℕ)(hm:0<m){f:ℝ→ℝ}(hf:Continuous f){b:ℝ}(hb:0<b):
    Tendsto (scaledIntegral m f b) (𝓝[>] 0) (𝓝 (f 0/(m:ℝ))):=by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact lower_limit m hm hf hb hx
  · intro x hx
    have H: -x<(-f 0)/(m:ℝ):=by rw [neg_div];linarith
    filter_upwards [lower_limit m hm hf.neg hb H] with s hs
    change -x<scaledIntegral m (fun u=> -f u) b s at hs
    rw [scale_neg] at hs
    linarith
#print axioms lower_limit
#print axioms actual_scaled_integral
end AdS5CFT4.Gauge.BrickWall
