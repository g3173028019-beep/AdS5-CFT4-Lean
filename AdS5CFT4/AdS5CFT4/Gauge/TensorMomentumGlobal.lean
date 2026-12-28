import AdS5CFT4.Gauge.TensorMomentumMatching
/-! An actual global solution of the original nonzero-frequency,
nonzero-spatial-momentum tensor equation, using the checked
piecewise vector FTC across the matching seam. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open scoped Topology ComplexConjugate
def kGlobal {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h) (s:ℝ):UP:=
    if s≤(narrowK k q h).a then kUVChart M s else kHorChart k q h s
theorem kGlobal_cont {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h):ContinuousOn (kGlobal M) exterior:=by
  let a:ℝ:=(narrowK k q h).a
  change ContinuousOn ((Iic a).piecewise (kUVChart M) (kHorChart k q h)) exterior
  apply ContinuousOn.piecewise
  · intro s hs
    have e:s=a:=frontier_Iic_subset a hs.2
    subst s;exact kMeet M
  · intro s hs;exact (kUVChart_contAt M hs.1.1).continuousWithinAt
  · apply (kHorChart_cont k q h).mono
    intro s hs
    have ge:s∈Ici a:=by simpa only [compl_Iic,closure_Ioi] using hs.2
    exact ⟨ge,hs.1.2⟩
theorem kPhysical_cont {q:ℂ} {k:ℝ} {W:ℝ→UP} (C:ContinuousOn W exterior):
    ContinuousOn (fun s=>canonicalRow q k s (W s)) exterior:=by
  intro s hs
  have A:ContinuousAt W s:=(C s hs).continuousAt (isOpen_Ioo.mem_nhds hs)
  have R:ContinuousAt (fun t:ℝ=>(t:ℂ)) s:=Complex.continuous_ofReal.continuousAt
  have F0:Continuous (fun t:ℝ=>(black t:ℂ)):=by unfold black;exact Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 4))
  have f:(black s:ℂ)≠0:=ofReal_ne_zero.mpr (bpos ⟨hs.1.le,hs.2⟩).ne'
  have r:(s:ℂ)≠0:=ofReal_ne_zero.mpr hs.1.ne'
  have K:ContinuousAt (fun t:ℝ=>(t:ℂ)^3/(black t:ℂ)) s:=(R.pow 3).div F0.continuousAt f
  have J:ContinuousAt (fun t:ℝ=>(q^2/(black t:ℂ)+(k:ℂ)^2)/(t:ℂ)^3) s:=
    ((continuousAt_const.div F0.continuousAt f).add continuousAt_const).div (R.pow 3) (pow_ne_zero _ r)
  exact ((K.mul A.snd).prodMk (J.mul A.fst)).continuousWithinAt
theorem kGlobal_row {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h):Solves q k (kGlobal M):=by
  let a:ℝ:=(narrowK k q h).a
  let W:=kGlobal M
  let g:=fun s=>canonicalRow q k s (W s)
  have C:=kGlobal_cont M
  have G:=kPhysical_cont (q:=q) (k:=k) C
  have hm:a∈exterior:=⟨band_a_pos _,(narrowK k q h).ahi⟩
  apply derivative_join hm C G
  · intro s hs
    have e:W s=kUVChart M s:=if_pos hs.2.le
    change HasDerivAt W (canonicalRow q k s (W s)) s
    rw [e]
    apply (kUVChart_row M hs).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs.2] with t ht;exact if_pos ht.le
  · intro s hs
    have e:W s=kHorChart k q h s:=if_neg hs.1.not_ge
    change HasDerivAt W (canonicalRow q k s (W s)) s
    rw [e]
    apply (kHorChart_d k h hs).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs.1] with t ht;exact if_neg (not_le.mpr ht)
theorem kGlobal_source {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h):
    Tendsto (fun s=>(kGlobal M s).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  apply ((kBoundary_source M).comp (uv_ratio_filter (narrowK k q h))).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrowK k q h)))] with s p
  unfold kGlobal;rw [if_pos p.le];rfl
theorem kGlobal_scaled {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h):
    Tendsto (fun s=>Complex.exp (q*(T s:ℂ))*(kGlobal M s).1) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  apply (kHor_scaled k h).congr'
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (narrowK k q h).ahi)] with s p
  unfold kGlobal;rw [if_neg p.not_ge]
theorem kGlobal_decay {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h):
    Tendsto (fun s=>(kGlobal M s).1) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun s=>(kGlobal M s).2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  obtain ⟨A,B⟩:=kHor_decay k h
  constructor
  · apply A.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (narrowK k q h).ahi)] with s p
    unfold kGlobal;rw [if_neg p.not_ge]
  · apply B.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (narrowK k q h).ahi)] with s p
    unfold kGlobal;rw [if_neg p.not_ge]
theorem kSource_nonzero {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h):M.a≠0:=by
  intro z
  have D:=kGlobal_row M
  have C:Tendsto (fun u=>(kBoundaryPair M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    have N:=normalCanon_limitK M.lawN
    have E:=N.const_mul M.b;simp only [mul_one] at E
    convert E using 1
    funext u;unfold kBoundaryPair;rw [z,zero_smul,zero_add];rfl
  have J:Tendsto (fun s=>(kGlobal M s).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    apply (C.comp (uv_ratio_filter (narrowK k q h))).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrowK k q h)))] with s p
    unfold kGlobal;rw [if_pos p.le];rfl
  have F:=kGlobal_source M;rw [z] at F
  have UV:Tendsto (fun s=>workC (kGlobal M s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp F).mul J
    simp only [map_zero,zero_mul] at E;exact E
  obtain ⟨A,B⟩:=kGlobal_decay M
  have IR:Tendsto (fun s=>workC (kGlobal M s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp A).mul B
    simp only [map_zero,zero_mul] at E;exact E
  have W:=no_growing_tensor h D UV IR
  have K:=kGlobal_scaled M
  have Z:∀ᶠ s in 𝓝[<] (1:ℝ),Complex.exp (q*(T s:ℂ))*(kGlobal M s).1=0:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hi lo
    rw [W s ⟨lo,hi⟩];simp
  exact one_ne_zero (tendsto_nhds_unique (K.congr' Z) tendsto_const_nhds)
def kNormalized {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h) (s:ℝ):UP:=M.a⁻¹•kGlobal M s
theorem kNormalized_row {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h):Solves q k (kNormalized M):=by
  intro s p
  apply ((kGlobal_row M s p).const_smul M.a⁻¹).congr_deriv
  unfold kNormalized canonicalRow
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem all_tensor_upper_plane (k:ℝ) {q:ℂ} (h:0<q.re):
    ∃W:ℝ→UP,Solves q k W ∧ Tendsto (fun s=>(W s).1) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
      Tendsto (fun s=>(W s).1) (𝓝[<] (1:ℝ)) (𝓝 0) ∧ Tendsto (fun s=>(W s).2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let M:=matchK k q h
  obtain ⟨F,J⟩:=kGlobal_decay M
  refine ⟨kNormalized M,kNormalized_row M,?_,?_,?_⟩
  · have W:=(kGlobal_source M).const_mul M.a⁻¹
    simpa [kNormalized,inv_mul_cancel₀ (kSource_nonzero M)] using W
  · have E:=F.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E
  · have E:=J.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E
#print axioms kGlobal_row
#print axioms all_tensor_upper_plane
end AdS5CFT4.Gauge.TensorMomentum

