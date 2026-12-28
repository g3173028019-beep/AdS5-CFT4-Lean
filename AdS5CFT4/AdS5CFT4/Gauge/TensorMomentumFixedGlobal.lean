import AdS5CFT4.Gauge.TensorMomentumFixedChart
/-! Fixed-band global solution of the actual finite-k tensor canonical row. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open scoped Topology
def kFixedGlobal {k:ℝ} {ω:ℂ} {J:KFixedJost k ω} (M:KFixedMatch k ω J) (s:ℝ):UP:=
   if s≤J.band.a then kFixedUVChart M s else kFixedHorChart J s
theorem kFixedGlobal_cont {k:ℝ} {ω:ℂ} {J:KFixedJost k ω} (M:KFixedMatch k ω J):ContinuousOn (kFixedGlobal M) exterior:=by
  let a:ℝ:=J.band.a
  change ContinuousOn ((Iic a).piecewise (kFixedUVChart M) (kFixedHorChart J)) exterior
  apply ContinuousOn.piecewise
  · intro s hs
    have e:s=a:=frontier_Iic_subset a hs.2
    subst s;exact kFixedMeet M
  · intro s hs;exact (kFixedUVChart_contAt M hs.1.1).continuousWithinAt
  · apply (kFixedHorChart_cont J).mono
    intro s hs
    have ge:s∈Ici a:=by simpa only [compl_Iic,closure_Ioi] using hs.2
    exact ⟨ge,hs.1.2⟩
theorem kFixedGlobal_row {k:ℝ} {ω:ℂ} {J:KFixedJost k ω} (M:KFixedMatch k ω J):
    ∀s∈exterior,HasDerivAt (kFixedGlobal M) (canonicalRow ω k s (kFixedGlobal M s)) s:=by
  let a:ℝ:=J.band.a
  let W:=kFixedGlobal M
  let g:=fun s=>canonicalRow ω k s (W s)
  have C:=kFixedGlobal_cont M
  have G:=kPhysical_cont (q:=ω) (k:=k) C
  have hm:a∈exterior:=⟨band_a_pos _,J.band.ahi⟩
  apply derivative_join hm C G
  · intro s hs
    have e:W s=kFixedUVChart M s:=if_pos hs.2.le
    change HasDerivAt W (canonicalRow ω k s (W s)) s
    rw [e]
    apply (kFixedUVChart_d M hs).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs.2] with t ht;exact if_pos ht.le
  · intro s hs
    have e:W s=kFixedHorChart J s:=if_neg hs.1.not_ge
    change HasDerivAt W (canonicalRow ω k s (W s)) s
    rw [e]
    apply (kFixedHorChart_d J hs).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs.1] with t ht;exact if_neg (not_le.mpr ht)
theorem kFixedGlobal_source {k:ℝ} {ω:ℂ} {J:KFixedJost k ω} (M:KFixedMatch k ω J):
    Tendsto (fun s=>(kFixedGlobal M s).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  apply ((kFixedBoundary_source M).comp (uv_ratio_filter J.band)).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos J.band))] with s p
  unfold kFixedGlobal;rw [if_pos p.le] <;>rfl
#print axioms kFixedGlobal_row
end AdS5CFT4.Gauge.TensorMomentum
