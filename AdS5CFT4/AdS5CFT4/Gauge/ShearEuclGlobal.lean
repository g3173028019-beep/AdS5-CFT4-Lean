import AdS5CFT4.Gauge.ShearEuclGlobalChart
import AdS5CFT4.Gauge.ShearRealGlobal
/-! Glue the two matched Euclidean canonical charts using the shared
actual vector-valued FTC at the seam. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter MeasureTheory RealFrequency
open scoped Topology
def globalFieldE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h) (s:ℝ):UP:=
   if s≤(narrow ω h).a then uvChartE M s else horChartE ω h s
theorem global_contE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h):ContinuousOn (globalFieldE M) exterior:=by
  let a:ℝ:=(narrow ω h).a
  change ContinuousOn ((Iic a).piecewise (uvChartE M) (horChartE ω h)) exterior
  apply ContinuousOn.piecewise
  · intro s hs
    have e:s=a:=frontier_Iic_subset a hs.2
    subst s;exact meetE M
  · intro s hs;exact (uvChartE_contAt M hs.1.1).continuousWithinAt
  · apply (horChartE_cont ω h).mono
    intro s hs
    have ge:s∈Ici a:=by simpa only [compl_Iic,closure_Ioi] using hs.2
    exact ⟨ge,hs.1.2⟩
theorem physicalVectorE_cont {ω:ℝ} {W:ℝ→UP} (C:ContinuousOn W exterior):
    ContinuousOn (fun s=>physicalVectorE ω s (W s)) exterior:=by
  intro s hs
  have A:ContinuousAt W s:=(C s hs).continuousAt (isOpen_Ioo.mem_nhds hs)
  have R:ContinuousAt (fun t:ℝ=>t) s:=continuous_id.continuousAt
  have F0:Continuous black:=by unfold black;exact continuous_const.sub (continuous_id.pow 4)
  have F:ContinuousAt black s:=F0.continuousAt
  have f: black s≠0:=(bpos ⟨hs.1.le,hs.2⟩).ne'
  have r:s≠0:=hs.1.ne'
  let k:ℝ→ℝ:=fun t=>t^3/black t
  let z:ℝ→ℝ:=fun t=> ω^2/(black t*t^3)
  have K:ContinuousAt k s:=(R.pow 3).div F f
  have Z:ContinuousAt z s:=continuousAt_const.div (F.mul (R.pow 3)) (mul_ne_zero f (pow_ne_zero 3 r))
  have KC:ContinuousAt (fun t:ℝ=>(k t:ℂ)) s:=Complex.continuous_ofReal.continuousAt.comp K
  have ZC:ContinuousAt (fun t:ℝ=>(z t:ℂ)) s:=Complex.continuous_ofReal.continuousAt.comp Z
  have P:ContinuousAt (fun t:ℝ=>((k t:ℂ)*(W t).2,(z t:ℂ)*(W t).1)) s:=(KC.mul A.snd).prodMk (ZC.mul A.fst)
  have E:(fun t:ℝ=>physicalVectorE ω t (W t))=(fun t:ℝ=>((k t:ℂ)*(W t).2,(z t:ℂ)*(W t).1)):=by
    funext t;unfold physicalVectorE k z;push_cast;rfl
  rw [E];exact P.continuousWithinAt
theorem actual_globalE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h):
    ∀s∈exterior,HasDerivAt (globalFieldE M) (physicalVectorE ω s (globalFieldE M s)) s:=by
  let a:ℝ:=(narrow ω h).a
  let W:=globalFieldE M
  let g:=fun s=>physicalVectorE ω s (W s)
  have C:=global_contE M
  have G:=physicalVectorE_cont (ω:=ω) C
  have hm:a∈exterior:=⟨band_a_pos _,(narrow ω h).ahi⟩
  apply derivative_join hm C G
  · intro s hs
    have e:W s=uvChartE M s:=if_pos hs.2.le
    change HasDerivAt W (physicalVectorE ω s (W s)) s
    rw [e]
    apply (uvChartE_d M hs).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs.2] with t ht;exact if_pos ht.le
  · intro s hs
    have e:W s=horChartE ω h s:=if_neg hs.1.not_ge
    change HasDerivAt W (physicalVectorE ω s (W s)) s
    rw [e]
    apply (horChartE_d h hs).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs.1] with t ht;exact if_neg (not_le.mpr ht)
theorem global_sourceE {ω:ℝ} {h:0<ω} (M:EuclMatching ω h):
    Tendsto (fun s=>(globalFieldE M s).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  apply ((boundary_sourceE M).comp (uv_ratio_filter (narrow ω h))).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrow ω h)))] with s p
  unfold globalFieldE;rw [if_pos p.le] <;>rfl
#print axioms actual_globalE
#print axioms global_sourceE
end AdS5CFT4.Gauge.ShearSpectral.Euclidean
