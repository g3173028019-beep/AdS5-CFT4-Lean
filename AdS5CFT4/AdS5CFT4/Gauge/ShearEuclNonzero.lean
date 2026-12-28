import AdS5CFT4.Gauge.ShearEuclHorizon
/-! Positivity of the original Euclidean action excludes a source-free
nonzero solution at Q>0. In contrast with real-frequency conserved
symplectic flux, real radial work is strictly increasing wherever the
solution is nonzero. This proves that the genuine damped branch can
always be normalized to unit source. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter RealFrequency
open scoped Topology ComplexConjugate
def workE (W:UP):ℝ:=(conj W.1*W.2).re
def absSq (z:ℂ):ℝ:=z.re^2+z.im^2
theorem absSq_nonneg (z:ℂ):0≤absSq z:=by unfold absSq;positivity
theorem absSq_eq_zero {z:ℂ} (h:absSq z=0):z=0:=by
  unfold absSq at h
  apply Complex.ext <;>simp
  · nlinarith [sq_nonneg z.im]
  · nlinarith [sq_nonneg z.re]
def workDensityE (Q s:ℝ) (W:UP):ℝ:=
  s^3/black s*absSq W.2+Q^2/(black s*s^3)*absSq W.1
theorem workE_d {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (hs:s∈exterior):
    HasDerivAt (fun t=>workE (globalFieldE M t)) (workDensityE Q s (globalFieldE M s)) s:=by
  have W:=actual_globalE M s hs
  have F:HasDerivAt (fun t=>(globalFieldE M t).1) (physicalVectorE Q s (globalFieldE M s)).1 s:=by simpa using W.hasFDerivAt.fst.hasDerivAt
  have J:HasDerivAt (fun t=>(globalFieldE M t).2) (physicalVectorE Q s (globalFieldE M s)).2 s:=by simpa using W.hasFDerivAt.snd.hasDerivAt
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s F
  apply (reCLM.hasFDerivAt.comp_hasDerivAt s (C.mul J)).congr_deriv
  let z:=globalFieldE M s
  have k:((s:ℂ)^3/(black s:ℂ))=(s^3/black s:ℝ):=by push_cast;rfl
  have c:((Q:ℂ)^2/((black s:ℂ)*(s:ℂ)^3))=(Q^2/(black s*s^3):ℝ):=by push_cast;rfl
  unfold workDensityE physicalVectorE
  rw [k,c]
  simp [absSq,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  simp only [←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero,sub_zero]
  ring
theorem workDensity_pos {Q s:ℝ} (h:0<Q) (hs:s∈exterior) (W:UP):
    0≤workDensityE Q s W ∧ (workDensityE Q s W=0→W.1=0):=by
  have f:=bpos ⟨hs.1.le,hs.2⟩
  have A:0<s^3/black s:=div_pos (pow_pos hs.1 _) f
  have B:0<Q^2/(black s*s^3):=div_pos (pow_pos h _) (mul_pos f (pow_pos hs.1 _))
  unfold workDensityE
  refine ⟨add_nonneg (mul_nonneg A.le (absSq_nonneg _)) (mul_nonneg B.le (absSq_nonneg _)),?_⟩
  intro e;apply absSq_eq_zero
  have N:=mul_nonneg A.le (absSq_nonneg W.2)
  have Z:Q^2/(black s*s^3)*absSq W.1=0:=by linarith [mul_nonneg B.le (absSq_nonneg W.1)]
  exact (mul_eq_zero.mp Z).resolve_left B.ne'
theorem workE_mono {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):MonotoneOn (fun s=>workE (globalFieldE M s)) exterior:=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun s hs=>(workE_d M hs).continuousAt.continuousWithinAt)
  · intro s hs;rw [isOpen_Ioo.interior_eq] at hs;exact (workE_d M hs).differentiableAt.differentiableWithinAt
  · intro s hs;rw [isOpen_Ioo.interior_eq] at hs;rw [(workE_d M hs).deriv]
    exact (workDensity_pos h hs _).1
theorem workE_ir {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (fun s=>workE (globalFieldE M s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  obtain ⟨A,B⟩:=horizon_decay h M
  have C:=(continuous_conj.continuousAt.tendsto.comp A).mul B
  simp only [map_zero,zero_mul] at C
  have R:Tendsto (fun z:ℂ=>z.re) (𝓝 0) (𝓝 0):=by simpa only [Complex.zero_re] using (continuous_re.continuousAt (x:=(0:ℂ))).tendsto
  exact R.comp C
theorem workE_uv {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) (z:M.a=0):
    Tendsto (fun s=>workE (globalFieldE M s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have C: Tendsto (fun u=>(boundaryPairE M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    have N:=normalCanon_limitE M.lawN
    have E:=N.const_mul M.b;simp only [mul_one] at E
    convert E using 1
    funext u;unfold boundaryPairE;rw [z,zero_smul,zero_add];rfl
  have D:Tendsto (fun s=>(globalFieldE M s).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    apply (C.comp (uv_ratio_filter (narrow Q h))).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrow Q h)))] with s p
    unfold globalFieldE;rw [if_pos p.le];rfl
  have A:=global_sourceE M;rw [z] at A
  have E:=(continuous_conj.continuousAt.tendsto.comp A).mul D
  simp only [map_zero,zero_mul] at E
  have R:Tendsto (fun z:ℂ=>z.re) (𝓝 0) (𝓝 0):=by simpa only [Complex.zero_re] using (continuous_re.continuousAt (x:=(0:ℂ))).tendsto
  exact R.comp E
theorem workE_zero {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) (z:M.a=0) {s:ℝ} (hs:s∈exterior):
    workE (globalFieldE M s)=0:=by
  have mon:=workE_mono M
  apply le_antisymm
  · apply ge_of_tendsto (workE_ir M)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hs.2)] with t ht ht'
    exact mon hs ⟨hs.1.trans ht',ht⟩ ht'.le
  · apply le_of_tendsto (workE_uv M z)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hs.1)] with t ht ht'
    exact mon ⟨ht,ht'.trans hs.2⟩ hs ht'.le
theorem euclidean_source_ne {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):M.a≠0:=by
  intro z
  have zeroField (s:ℝ) (hs:s∈exterior):(globalFieldE M s).1=0:=by
    have w:HasDerivAt (fun t=>workE (globalFieldE M t)) 0 s:=by
      apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact workE_zero M z ht
    exact (workDensity_pos h hs _).2 ((workE_d M hs).unique w)
  have K:=scaled_horizon_field h M
  have Z:∀ᶠ s in 𝓝[<] (1:ℝ),(Real.exp (Q*T s):ℂ)*(globalFieldE M s).1=0:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hi lo
    rw [zeroField s ⟨lo,hi⟩,mul_zero]
  exact one_ne_zero (tendsto_nhds_unique (K.congr' Z) tendsto_const_nhds)
def normalizedE {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) (s:ℝ):UP:=(M.a⁻¹)•globalFieldE M s
theorem normalizedE_source {Q:ℝ} {h:0<Q} (M:EuclMatching Q h):
    Tendsto (fun s=>(normalizedE M s).1) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have W:=(global_sourceE M).const_mul M.a⁻¹
  simpa [normalizedE,inv_mul_cancel₀ (euclidean_source_ne M)] using W
#print axioms workE_d
#print axioms euclidean_source_ne
#print axioms normalizedE_source
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

