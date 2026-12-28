import AdS5CFT4.Gauge.TensorMomentumFixedLimits
/-! Nonzero-k fixed-band source cannot vanish by the original weighted work theorem; genuine finite renormalized current. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open scoped Topology ComplexConjugate
theorem kFixedSource_ne {k:ℝ} {q:ℂ} {K:KFixedJost k q} (M:KFixedMatch k q K):M.a≠0:=by
  intro z
  have D:Solves q k (kFixedGlobal M):=kFixedGlobal_row M
  have C:Tendsto (fun u=>(kFixedBoundary M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    have N:=normalCanon_limitK M.lawN
    have E:=N.const_mul M.b;simp only [mul_one] at E
    convert E using 1
    funext u;unfold kFixedBoundary;rw [z,zero_smul,zero_add];rfl
  have J:Tendsto (fun s=>(kFixedGlobal M s).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    apply (C.comp (uv_ratio_filter K.band)).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos K.band))] with s p
    unfold kFixedGlobal;rw [if_pos p.le];rfl
  have F:=kFixedGlobal_source M;rw [z] at F
  have UV:Tendsto (fun s=>workC (kFixedGlobal M s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp F).mul J
    simp only [map_zero,zero_mul] at E;exact E
  obtain ⟨A,B⟩:=kFixedHorizon_decay M
  have IR:Tendsto (fun s=>workC (kFixedGlobal M s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp A).mul B
    simp only [map_zero,zero_mul] at E;exact E
  have W:=no_growing_tensor K.pos D UV IR
  have K:=kFixedScaled_horizon M
  have Z:∀ᶠ s in 𝓝[<] (1:ℝ),Complex.exp (q*(T s:ℂ))*(kFixedGlobal M s).1=0:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hi lo
    rw [W s ⟨lo,hi⟩];simp
  exact one_ne_zero (tendsto_nhds_unique (K.congr' Z) tendsto_const_nhds)
def kFixedNormalized {k:ℝ} {q:ℂ} {K:KFixedJost k q} (M:KFixedMatch k q K) (s:ℝ):UP:=(M.a⁻¹)•kFixedGlobal M s
theorem kFixedNormalized_row {k:ℝ} {q:ℂ} {K:KFixedJost k q} (M:KFixedMatch k q K):
    Solves q k (kFixedNormalized M):=by
  intro s hs
  apply ((kFixedGlobal_row M s hs).const_smul M.a⁻¹).congr_deriv
  unfold kFixedNormalized canonicalRow
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem kFixedNormalized_source {k:ℝ} {q:ℂ} {K:KFixedJost k q} (M:KFixedMatch k q K):
    Tendsto (fun s=>(kFixedNormalized M s).1) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have W:=(kFixedGlobal_source M).const_mul M.a⁻¹
  simpa [kFixedNormalized,inv_mul_cancel₀ (kFixedSource_ne M)] using W
theorem kFixedBoundaryCanon_finite {k:ℝ} {q:ℂ} {K:KFixedJost k q} (M:KFixedMatch k q K):
    Tendsto (fun u=>(kFixedBoundary M u).2-M.a*counterC M.e (us K.band u)) (𝓝[>] (0:ℝ)) (𝓝 (M.a*betaC M.e+4*M.b)):=by
  have A:=(uvCanonK_finite M.lawS).const_mul M.a
  have B:=(uvCanonK_finite M.lawN).const_mul M.b
  simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one] at A B
  have E:=A.add B
  rw [mul_comm M.b 4] at E
  apply E.congr'
  filter_upwards with u
  unfold kFixedBoundary uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
theorem kFixed_finite_response {k:ℝ} {q:ℂ} {K:KFixedJost k q} (M:KFixedMatch k q K):
    Tendsto (fun s=>(kFixedNormalized M s).2-counterC M.e s) (𝓝[>] (0:ℝ)) (𝓝 (betaC M.e+4*M.b/M.a)):=by
  have E:=((kFixedBoundaryCanon_finite M).comp (uv_ratio_filter K.band)).const_mul M.a⁻¹
  have n:=kFixedSource_ne M
  have e:M.a⁻¹*(M.a*betaC M.e+4*M.b)=betaC M.e+4*M.b/M.a:=by field_simp [n] <;>ring
  rw [e] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos K.band))] with s (p:0<s) t
  have r:us K.band (s/K.band.a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold kFixedNormalized kFixedGlobal kFixedUVChart;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_snd,smul_eq_mul]
  field_simp [n] <;>ring
#print axioms kFixedSource_ne
#print axioms kFixed_finite_response
end AdS5CFT4.Gauge.TensorMomentum
