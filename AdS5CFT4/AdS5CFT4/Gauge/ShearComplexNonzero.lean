import AdS5CFT4.Gauge.ShearComplexHorizon
import AdS5CFT4.Gauge.ShearComplexWork
/-! Every complex frequency in the retarded open half-plane admits
an actual damped original canonical tensor with nonzero UV source.
The independent true UV Wronskian matches the horizon fixed point;
the signed-imaginary or real work theorem excludes a source-free
matched state. This closes pointwise existence, not yet holomorphy. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open scoped Topology ComplexConjugate
theorem complex_source_ne {q:ℂ} {h:0<q.re} (M:ComplexMatching q h):M.a≠0:=by
  intro z
  have D:SolvesC q (globalFieldC M):=actual_globalC M
  have C:Tendsto (fun u=>(boundaryPairC M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    have N:=normalCanon_limitC M.lawN
    have E:=N.const_mul M.b;simp only [mul_one] at E
    convert E using 1
    funext u;unfold boundaryPairC;rw [z,zero_smul,zero_add];rfl
  have J:Tendsto (fun s=>(globalFieldC M s).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    apply (C.comp (uv_ratio_filter (cBand q h))).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (cBand q h)))] with s p
    unfold globalFieldC;rw [if_pos p.le];rfl
  have F:=global_sourceC M;rw [z] at F
  have UV:Tendsto (fun s=>workC (globalFieldC M s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp F).mul J
    simp only [map_zero,zero_mul] at E;exact E
  obtain ⟨A,B⟩:=horizonC_decay h M
  have IR:Tendsto (fun s=>workC (globalFieldC M s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp A).mul B
    simp only [map_zero,zero_mul] at E;exact E
  have W:=zero_work_unique h D UV IR
  have K:=scaled_complex_horizon h M
  have Z:∀ᶠ s in 𝓝[<] (1:ℝ),Complex.exp (q*(T s:ℂ))*(globalFieldC M s).1=0:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hi lo
    rw [W s ⟨lo,hi⟩];simp
  exact one_ne_zero (tendsto_nhds_unique (K.congr' Z) tendsto_const_nhds)
def normalizedC {q:ℂ} {h:0<q.re} (M:ComplexMatching q h) (s:ℝ):UP:=(M.a⁻¹)•globalFieldC M s
theorem normalizedC_row {q:ℂ} {h:0<q.re} (M:ComplexMatching q h):
    SolvesC q (normalizedC M):=by
  intro s hs
  apply ((actual_globalC M s hs).const_smul M.a⁻¹).congr_deriv
  unfold normalizedC complexCanonicalRow physicalVectorC
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem normalizedC_source {q:ℂ} {h:0<q.re} (M:ComplexMatching q h):
    Tendsto (fun s=>(normalizedC M s).1) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have W:=(global_sourceC M).const_mul M.a⁻¹
  simpa [normalizedC,inv_mul_cancel₀ (complex_source_ne M)] using W
theorem all_upper_halfplane {ω:ℂ} (h:0<ω.im):
    ∃W:ℝ→UP,SolvesC (-I*ω) W ∧
      Tendsto (fun s=>(W s).1) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
      Tendsto (fun s=>(W s).1) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
      Tendsto (fun s=>(W s).2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let q:ℂ:= -I*ω
  have p:0<q.re:=by unfold q;simp [Complex.mul_re];exact h
  let M:=matchingC q p
  obtain ⟨F,J⟩:=horizonC_decay p M
  refine ⟨normalizedC M,normalizedC_row M,normalizedC_source M,?_,?_⟩
  · have E:=F.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E
  · have E:=J.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E
#print axioms complex_source_ne
#print axioms all_upper_halfplane
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

