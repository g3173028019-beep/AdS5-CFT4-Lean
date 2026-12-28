import AdS5CFT4.Gauge.GPPZInertNorm
import AdS5CFT4.Moduli.RGGPPZTensorNormLimit
/-! True two independent cutoff limits of the physical inert norm.
Reuse only actual GPPZ gap endpoint map and continuous integral
primitive, not the distinct tensor radial profile/weight. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZInert
open Real Filter Set MeasureTheory
open AdS5CFT4.Moduli.RGWall.GPPZ
open scoped Topology Interval

theorem actual_inner_limit {L:ℝ}(hl:0<L)(n m:ℕ):
    Tendsto (fun z:ℝ×ℝ=>∫u in z.1..z.2,exp (2*warp L u)*η n L u*η m L u)
      ((𝓝[>] (0:ℝ))×ˢ atTop)
      (𝓝 (∫v in (0:ℝ)..1,innerDensity L n m v)):=by
  let f:=innerDensity L n m
  let P:=fun v:ℝ=>∫x in (0:ℝ)..v,f x
  have fc:Continuous f:=by unfold f innerDensity weight;fun_prop (disch:=exact F_cont _)
  have Pc:Continuous P:=continuous_iff_continuousAt.2 (fun v=>(fc.integral_hasStrictDerivAt 0 v).hasDerivAt.continuousAt)
  have A: Tendsto (fun z:ℝ×ℝ=>P (gap L z.1)) ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝 (P 0)):=
    ((Pc.continuousAt.tendsto.comp (Tensor.gap_IR L))).comp tendsto_fst
  have B:Tendsto (fun z:ℝ×ℝ=>P (gap L z.2)) ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝 (P 1)):=
    ((Pc.continuousAt.tendsto.comp (Tensor.gap_UV hl))).comp tendsto_snd
  have e:=B.sub A
  have p0:P 0=0:=by unfold P;simp
  rw [p0,sub_zero] at e
  apply e.congr'
  have tf:Tendsto (fun z:ℝ×ℝ=>z.1) ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝[>] (0:ℝ)):=tendsto_fst
  have ts:Tendsto (fun z:ℝ×ℝ=>z.2) ((𝓝[>] (0:ℝ))×ˢ atTop) atTop:=tendsto_snd
  have ap:∀ᶠ z:ℝ×ℝ in ((𝓝[>] (0:ℝ))×ˢ atTop),0<z.1:=tf.eventually self_mem_nhdsWithin
  have al:∀ᶠ z:ℝ×ℝ in ((𝓝[>] (0:ℝ))×ˢ atTop),z.1<1:=
    tf.eventually ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have bg:∀ᶠ z:ℝ×ℝ in ((𝓝[>] (0:ℝ))×ˢ atTop),1<z.2:=ts.eventually (eventually_gt_atTop 1)
  filter_upwards [ap,al,bg] with z a b c
  rw [cutoff_inner hl a (by linarith :z.1≤z.2)]
  unfold P
  change (∫x in 0..gap L z.2,f x)-(∫x in 0..gap L z.1,f x)=∫x in gap L z.1..gap L z.2,f x
  have E:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (fc.intervalIntegrable (0:ℝ) (gap L z.1))
    (fc.intervalIntegrable (gap L z.1) (gap L z.2))
  linarith only [E]

theorem true_normalizable_tower {L:ℝ}(hl:0<L)(n:ℕ):
    Tendsto (fun z:ℝ×ℝ=>∫u in z.1..z.2,exp (2*warp L u)*(η n L u)^2)
      ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝 (∫v in (0:ℝ)..1,innerDensity L n n v)) ∧
    0<∫v in (0:ℝ)..1,innerDensity L n n v:=by
  have E:=actual_inner_limit hl n n
  have A(u:ℝ):exp (2*warp L u)*η n L u*η n L u=exp (2*warp L u)*(η n L u)^2:=by ring
  simp_rw [A] at E
  exact ⟨E,positive_norm hl n⟩

theorem actual_zero_norm {L:ℝ}(hl:0<L):
    Tendsto (fun z:ℝ×ℝ=>∫u in z.1..z.2,exp (2*warp L u)*(η 0 L u)^2)
      ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝 (L/12)):=by
  rw [←zero_norm L]
  exact (true_normalizable_tower hl 0).1
#print axioms true_normalizable_tower
#print axioms actual_zero_norm
end AdS5CFT4.Gauge.GPPZInert
