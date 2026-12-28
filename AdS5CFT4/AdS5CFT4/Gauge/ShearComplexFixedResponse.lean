import AdS5CFT4.Gauge.ShearComplexFixedLimits
import AdS5CFT4.Gauge.ShearComplexDirichletUnique
/-! The actual fixed-band match has a nonzero UV source and finite
renormalized response. The proof uses the very same original complex
canonical work theorem, not a boundary fit. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open scoped Topology ComplexConjugate
theorem fixedSource_ne {q:ℂ} {K:FixedJost q} (M:FixedMatch q K):M.a≠0:=by
  intro z
  have D:SolvesC q (fixedGlobalField M):=fixed_actual_global M
  have C:Tendsto (fun u=>(fixedBoundaryPair M u).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    have N:=normalCanon_limitC M.lawN
    have E:=N.const_mul M.b;simp only [mul_one] at E
    convert E using 1
    funext u;unfold fixedBoundaryPair;rw [z,zero_smul,zero_add];rfl
  have J:Tendsto (fun s=>(fixedGlobalField M s).2) (𝓝[>] (0:ℝ)) (𝓝 (M.b*4)):=by
    apply (C.comp (uv_ratio_filter K.band)).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos K.band))] with s p
    unfold fixedGlobalField;rw [if_pos p.le];rfl
  have F:=fixedGlobal_source M;rw [z] at F
  have UV:Tendsto (fun s=>workC (fixedGlobalField M s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp F).mul J
    simp only [map_zero,zero_mul] at E;exact E
  obtain ⟨A,B⟩:=fixedHorizon_decay M
  have IR:Tendsto (fun s=>workC (fixedGlobalField M s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=(continuous_conj.continuousAt.tendsto.comp A).mul B
    simp only [map_zero,zero_mul] at E;exact E
  have W:=zero_work_unique K.pos D UV IR
  have K:=fixedScaled_horizon M
  have Z:∀ᶠ s in 𝓝[<] (1:ℝ),Complex.exp (q*(T s:ℂ))*(fixedGlobalField M s).1=0:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hi lo
    rw [W s ⟨lo,hi⟩];simp
  exact one_ne_zero (tendsto_nhds_unique (K.congr' Z) tendsto_const_nhds)
def fixedNormalized {q:ℂ} {K:FixedJost q} (M:FixedMatch q K) (s:ℝ):UP:=(M.a⁻¹)•fixedGlobalField M s
theorem fixedNormalized_row {q:ℂ} {K:FixedJost q} (M:FixedMatch q K):
    SolvesC q (fixedNormalized M):=by
  intro s hs
  apply ((fixed_actual_global M s hs).const_smul M.a⁻¹).congr_deriv
  unfold fixedNormalized complexCanonicalRow physicalVectorC
  ext1 <;>simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;>ring
theorem fixedNormalized_source {q:ℂ} {K:FixedJost q} (M:FixedMatch q K):
    Tendsto (fun s=>(fixedNormalized M s).1) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have W:=(fixedGlobal_source M).const_mul M.a⁻¹
  simpa [fixedNormalized,inv_mul_cancel₀ (fixedSource_ne M)] using W
theorem fixedBoundaryCanon_finite {q:ℂ} {K:FixedJost q} (M:FixedMatch q K):
    Tendsto (fun u=>(fixedBoundaryPair M u).2-M.a*counterC q (us K.band u)) (𝓝[>] (0:ℝ)) (𝓝 (M.a*betaC q+4*M.b)):=by
  have A:=(uvCanon_finite M.lawS).const_mul M.a
  have B:=(uvCanon_finite M.lawN).const_mul M.b
  simp only [one_mul,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one] at A B
  have E:=A.add B
  rw [mul_comm M.b 4] at E
  apply E.congr'
  filter_upwards with u
  unfold fixedBoundaryPair uvPairC;simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul];ring
theorem fixed_finite_response {q:ℂ} {K:FixedJost q} (M:FixedMatch q K):
    Tendsto (fun s=>(fixedNormalized M s).2-counterC q s) (𝓝[>] (0:ℝ)) (𝓝 (betaC q+4*M.b/M.a)):=by
  have E:=((fixedBoundaryCanon_finite M).comp (uv_ratio_filter K.band)).const_mul M.a⁻¹
  have n:=fixedSource_ne M
  have e:M.a⁻¹*(M.a*betaC q+4*M.b)=betaC q+4*M.b/M.a:=by field_simp [n] <;>ring
  rw [e] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos K.band))] with s (p:0<s) t
  have r:us K.band (s/K.band.a)=s:=by unfold us;field_simp [(band_a_pos _).ne']
  unfold fixedNormalized fixedGlobalField fixedUVChart;rw [if_pos t.le]
  simp only [Function.comp_apply,r,Prod.smul_snd,smul_eq_mul]
  field_simp [n] <;>ring
#print axioms fixedSource_ne
#print axioms fixed_finite_response
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
