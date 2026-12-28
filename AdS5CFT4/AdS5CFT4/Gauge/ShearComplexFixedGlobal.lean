import AdS5CFT4.Gauge.ShearComplexFixedChart
/-! Global original radial canonical solution upon fixed-band gluing. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open scoped Topology
def fixedGlobalField {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J) (s:ℝ):UP:=
   if s≤J.band.a then fixedUVChart M s else fixedHorChart J s
theorem fixedGlobal_cont {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J):ContinuousOn (fixedGlobalField M) exterior:=by
  let a:ℝ:=J.band.a
  change ContinuousOn ((Iic a).piecewise (fixedUVChart M) (fixedHorChart J)) exterior
  apply ContinuousOn.piecewise
  · intro s hs
    have e:s=a:=frontier_Iic_subset a hs.2
    subst s;exact fixedMeet M
  · intro s hs;exact (fixedUVChart_contAt M hs.1.1).continuousWithinAt
  · apply (fixedHorChart_cont J).mono
    intro s hs
    have ge:s∈Ici a:=by simpa only [compl_Iic,closure_Ioi] using hs.2
    exact ⟨ge,hs.1.2⟩
theorem fixed_actual_global {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J):
    ∀s∈exterior,HasDerivAt (fixedGlobalField M) (physicalVectorC ω s (fixedGlobalField M s)) s:=by
  let a:ℝ:=J.band.a
  let W:=fixedGlobalField M
  let g:=fun s=>physicalVectorC ω s (W s)
  have C:=fixedGlobal_cont M
  have G:=physicalVectorC_cont (ω:=ω) C
  have hm:a∈exterior:=⟨band_a_pos _,J.band.ahi⟩
  apply derivative_join hm C G
  · intro s hs
    have e:W s=fixedUVChart M s:=if_pos hs.2.le
    change HasDerivAt W (physicalVectorC ω s (W s)) s
    rw [e]
    apply (fixedUVChart_d M hs).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs.2] with t ht;exact if_pos ht.le
  · intro s hs
    have e:W s=fixedHorChart J s:=if_neg hs.1.not_ge
    change HasDerivAt W (physicalVectorC ω s (W s)) s
    rw [e]
    apply (fixedHorChart_d J hs).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs.1] with t ht;exact if_neg (not_le.mpr ht)
theorem fixedGlobal_source {ω:ℂ} {J:FixedJost ω} (M:FixedMatch ω J):
    Tendsto (fun s=>(fixedGlobalField M s).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  apply ((fixedBoundary_source M).comp (uv_ratio_filter J.band)).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos J.band))] with s p
  unfold fixedGlobalField;rw [if_pos p.le] <;>rfl
#print axioms fixed_actual_global
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
