import AdS5CFT4.Gauge.TensorZeroGlobal
/-! True static matched source is nonzero by static positive work and regular horizon; finite canonical UV response from actual basis. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open scoped Topology ComplexConjugate
theorem zeroSource_ne {k:ℝ} {B:Band} (M:ZeroMatch k B):M.a≠0:=by
  intro z
  have D:Solves 0 k (zeroGlobal M):=zeroGlobal_row M
  have C:Tendsto (fun u=>(zeroBoundary M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    have N:=normalCanon_limitK M.lawN
    have E:=N.const_mul M.b;simp only [mul_one] at E
    convert E using 1
    funext u;unfold zeroBoundary;rw [z,zero_smul,zero_add];rfl
  have J:Tendsto (fun s=>(zeroGlobal M s).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    apply (C.comp (uv_ratio_filter B)).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s p
    unfold zeroGlobal;rw [if_pos p.le];rfl
  have F:=zeroGlobal_source M;rw [z] at F
  have UV:Tendsto (fun s=>workC (zeroGlobal M s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp F).mul J
    simp only [map_zero,zero_mul] at E;exact E
  have A: Tendsto (fun s=>(zeroGlobal M s).1) (𝓝[<] (1:ℝ)) (𝓝 (1:ℂ)):= (continuous_fst.tendsto _).comp (zeroGlobal_horizon M)
  have D0:Tendsto (fun s=>(zeroGlobal M s).2) (𝓝[<] (1:ℝ)) (𝓝 (0:ℂ)):= (continuous_snd.tendsto _).comp (zeroGlobal_horizon M)
  have IR:Tendsto (fun s=>workC (zeroGlobal M s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp A).mul D0
    simp only [mul_zero] at E;exact E
  have W:=static_no_source D UV IR F
  have Z:∀ᶠ s in 𝓝[<] (1:ℝ),(zeroGlobal M s).1=0:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hi lo
    rw [W s ⟨lo,hi⟩];rfl
  exact one_ne_zero (tendsto_nhds_unique (A.congr' Z) tendsto_const_nhds)
def zeroNormalized {k:ℝ} {B:Band} (M:ZeroMatch k B) (s:ℝ):UP:=(M.a⁻¹)•zeroGlobal M s
theorem zeroNormalized_row {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Solves 0 k (zeroNormalized M):=by
  intro s hs
  apply ((zeroGlobal_row M s hs).const_smul M.a⁻¹).congr_deriv
  unfold zeroNormalized canonicalRow
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem zeroNormalized_source {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (fun s=>(zeroNormalized M s).1) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have W:=(zeroGlobal_source M).const_mul M.a⁻¹
  simpa [zeroNormalized,inv_mul_cancel₀ (zeroSource_ne M)] using W
theorem zeroBoundaryCanon_finite {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (fun u=>(zeroBoundary M u).2-M.a*counterC (k:ℂ) (us B u)) (𝓝[>] (0:ℝ)) (𝓝 (M.a*betaC (k:ℂ)+4*M.b)):=by
  have A:=(uvCanonK_finite M.lawS).const_mul M.a
  have B:=(uvCanonK_finite M.lawN).const_mul M.b
  simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one] at A B
  have E:=A.add B
  rw [mul_comm M.b 4] at E
  apply E.congr'
  filter_upwards with u
  unfold zeroBoundary uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
theorem zero_finite_response {k:ℝ} {B:Band} (M:ZeroMatch k B):
    Tendsto (fun s=>(zeroNormalized M s).2-counterC (k:ℂ) s) (𝓝[>] (0:ℝ)) (𝓝 (betaC (k:ℂ)+4*M.b/M.a)):=by
  have E:=((zeroBoundaryCanon_finite M).comp (uv_ratio_filter B)).const_mul M.a⁻¹
  have n:=zeroSource_ne M
  have e:M.a⁻¹*(M.a*betaC (k:ℂ)+4*M.b)=betaC (k:ℂ)+4*M.b/M.a:=by field_simp [n] <;>ring
  rw [e] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s (p:0<s) t
  have r:us B (s/B.a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold zeroNormalized zeroGlobal zeroUVChart;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_snd,smul_eq_mul]
  field_simp [n] <;>ring
#print axioms zeroSource_ne
#print axioms zero_finite_response
end AdS5CFT4.Gauge.TensorMomentum.Static
