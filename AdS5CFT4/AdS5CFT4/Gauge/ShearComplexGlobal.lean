import AdS5CFT4.Gauge.ShearComplexGlobalChart
import AdS5CFT4.Gauge.ShearRealGlobal
/-! Glue the two matched Euclidean canonical charts using the shared
actual vector-valued FTC at the seam. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter MeasureTheory RealFrequency
open scoped Topology
def globalFieldC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h) (s:ℝ):UP:=
   if s≤(cBand ω h).a then uvChartC M s else horChartC ω h s
theorem global_contC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h):ContinuousOn (globalFieldC M) exterior:=by
  let a:ℝ:=(cBand ω h).a
  change ContinuousOn ((Iic a).piecewise (uvChartC M) (horChartC ω h)) exterior
  apply ContinuousOn.piecewise
  · intro s hs
    have e:s=a:=frontier_Iic_subset a hs.2
    subst s;exact meetC M
  · intro s hs;exact (uvChartC_contAt M hs.1.1).continuousWithinAt
  · apply (horChartC_cont ω h).mono
    intro s hs
    have ge:s∈Ici a:=by simpa only [compl_Iic,closure_Ioi] using hs.2
    exact ⟨ge,hs.1.2⟩
theorem physicalVectorC_cont {ω:ℂ} {W:ℝ→UP} (C:ContinuousOn W exterior):
    ContinuousOn (fun s=>physicalVectorC ω s (W s)) exterior:=by
  intro s hs
  have A:ContinuousAt W s:=(C s hs).continuousAt (isOpen_Ioo.mem_nhds hs)
  have R:ContinuousAt (fun t:ℝ=>t) s:=continuous_id.continuousAt
  have F0:Continuous black:=by unfold black;exact continuous_const.sub (continuous_id.pow 4)
  have F:ContinuousAt black s:=F0.continuousAt
  have f: black s≠0:=(bpos ⟨hs.1.le,hs.2⟩).ne'
  have r:s≠0:=hs.1.ne'
  let k:ℝ→ℝ:=fun t=>t^3/black t
  let z:ℝ→ℝ:=fun t=>1/(black t*t^3)
  have K:ContinuousAt k s:=(R.pow 3).div F f
  have Z:ContinuousAt z s:=continuousAt_const.div (F.mul (R.pow 3)) (mul_ne_zero f (pow_ne_zero 3 r))
  have KC:ContinuousAt (fun t:ℝ=>(k t:ℂ)) s:=Complex.continuous_ofReal.continuousAt.comp K
  have ZC:ContinuousAt (fun t:ℝ=>(z t:ℂ)) s:=Complex.continuous_ofReal.continuousAt.comp Z
  have P:ContinuousAt (fun t:ℝ=>((k t:ℂ)*(W t).2,ω^2*(z t:ℂ)*(W t).1)) s:=(KC.mul A.snd).prodMk ((ZC.const_mul (ω^2)).mul A.fst)
  have E:(fun t:ℝ=>physicalVectorC ω t (W t))=(fun t:ℝ=>((k t:ℂ)*(W t).2,ω^2*(z t:ℂ)*(W t).1)):=by
    funext t;unfold physicalVectorC k z;push_cast
    ext1 <;>simp only [Prod.fst,Prod.snd] <;>ring
  rw [E];exact P.continuousWithinAt
theorem actual_globalC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h):
    ∀s∈exterior,HasDerivAt (globalFieldC M) (physicalVectorC ω s (globalFieldC M s)) s:=by
  let a:ℝ:=(cBand ω h).a
  let W:=globalFieldC M
  let g:=fun s=>physicalVectorC ω s (W s)
  have C:=global_contC M
  have G:=physicalVectorC_cont (ω:=ω) C
  have hm:a∈exterior:=⟨band_a_pos _,(cBand ω h).ahi⟩
  apply derivative_join hm C G
  · intro s hs
    have e:W s=uvChartC M s:=if_pos hs.2.le
    change HasDerivAt W (physicalVectorC ω s (W s)) s
    rw [e]
    apply (uvChartC_d M hs).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs.2] with t ht;exact if_pos ht.le
  · intro s hs
    have e:W s=horChartC ω h s:=if_neg hs.1.not_ge
    change HasDerivAt W (physicalVectorC ω s (W s)) s
    rw [e]
    apply (horChartC_d h hs).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs.1] with t ht;exact if_neg (not_le.mpr ht)
theorem global_sourceC {ω:ℂ} {h:0<ω.re} (M:ComplexMatching ω h):
    Tendsto (fun s=>(globalFieldC M s).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  apply ((boundary_sourceC M).comp (uv_ratio_filter (cBand ω h))).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (cBand ω h)))] with s p
  unfold globalFieldC;rw [if_pos p.le] <;>rfl
#print axioms actual_globalC
#print axioms global_sourceC
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
