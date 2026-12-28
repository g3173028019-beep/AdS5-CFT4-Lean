import AdS5CFT4.Gauge.TensorMomentumDirichletUnique
/-! Fixed and adaptive finite-k matching charts yield one physical
normalized solution and renormalized response. Effective square-root
sign choices have no physical effect on the UV subtractions. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open scoped Topology
theorem kFixed_boundaryData {k:ℝ} {q:ℂ} {K:KFixedJost k q} (M:KFixedMatch k q K):
    BoundaryDataC M.e (kFixedNormalized M):=by
  let B:=K.band
  have n:=kFixedSource_ne M
  have F:=((kFixedBoundary_source2 M).comp (uv_ratio_filter B)).const_mul M.a⁻¹
  have E:=((kFixedBoundary_canon2 M).comp (uv_ratio_filter B)).const_mul M.a⁻¹
  have e:M.a⁻¹*(M.a*alphaC M.e)=alphaC M.e:=by field_simp [n]
  have ee:M.a⁻¹*(M.a*2*alphaC M.e)=2*alphaC M.e:=by field_simp [n]
  rw [e] at F;rw [ee] at E
  obtain ⟨A,D⟩:=kFixedHorizon_decay M
  refine ⟨?_,?_,?_,?_⟩
  · apply F.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s (p:0<s) t
    have r:us B (s/B.a)=s:=by unfold us;field_simp [(band_a_pos B).ne']
    unfold kFixedNormalized kFixedGlobal kFixedUVChart;rw [if_pos t.le]
    simp only [Function.comp_apply,Prod.smul_fst,smul_eq_mul]
    dsimp only [B] at r ⊢
    rw [r]
    field_simp [n,ofReal_ne_zero.mpr p.ne'] <;>ring
  · apply E.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s t
    have r:us B (s/B.a)=s:=by unfold us;field_simp [(band_a_pos B).ne']
    unfold kFixedNormalized kFixedGlobal kFixedUVChart;rw [if_pos t.le]
    simp only [Function.comp_apply,Prod.smul_snd,smul_eq_mul]
    dsimp only [B] at r ⊢
    rw [r];ring
  · have E:=A.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E
  · have E:=D.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E

def adaptiveKFixed (k:ℝ) {q:ℂ} (h:0<q.re):KFixedJost k q:=
  ⟨h,narrowK k q h,tensorMode k q h,fun t p=>tensor_mode_law h k p⟩
def adaptKMatch {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h):KFixedMatch k q (adaptiveKFixed k h):=
  ⟨M.e,M.eff,M.S,M.N,M.lawS,M.lawN,M.a,M.b,M.matching⟩
theorem adaptK_normalized {k:ℝ} {q:ℂ} {h:0<q.re} (M:KMatching k q h) (s:ℝ):
    kFixedNormalized (adaptKMatch M) s=kNormalized M s:=rfl
theorem effective_alpha {e f:ℂ} (E:e^2=f^2):alphaC e=alphaC f:=by unfold alphaC;rw [E]
theorem effective_beta {e f:ℂ} (E:e^2=f^2):betaC e=betaC f:=by unfold betaC;rw [show e^4=(e^2)^2 by ring,show f^4=(f^2)^2 by ring,E]
theorem effective_counter {e f:ℂ} (E:e^2=f^2) (s:ℝ):counterC e s=counterC f s:=by
  unfold counterC;rw [effective_alpha E,effective_beta E]
theorem kFixed_equal_normalized {k:ℝ} {q:ℂ} {K:KFixedJost k q} (F:KFixedMatch k q K) (M:KMatching k q K.pos):
    ∀s∈exterior,kFixedNormalized F s=kNormalized M s:=by
  have E:F.e^2=M.e^2:=F.eff.trans M.eff.symm
  have X:=kFixed_boundaryData (adaptKMatch M)
  have Y:BoundaryDataC F.e (kNormalized M):=by
    change BoundaryDataC M.e (kFixedNormalized (adaptKMatch M)) at X
    unfold BoundaryDataC at X ⊢
    simp_rw [adaptK_normalized] at X
    simpa only [effective_alpha E] using X
  exact tensor_dirichlet_unique K.pos (kFixedNormalized_row F) (kNormalized_row M) (kFixed_boundaryData F) Y
theorem kFinite_chart_independent {k:ℝ} {q:ℂ} {K:KFixedJost k q} (F:KFixedMatch k q K) (M:KMatching k q K.pos):
    betaC F.e+4*F.b/F.a=betaC M.e+4*M.b/M.a:=by
  have A:=kFixed_finite_response F
  have B:=k_finite_response M
  have E:=kFixed_equal_normalized F M
  apply tendsto_nhds_unique _ B
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with s (u:0<s) v
  rw [E s ⟨u,v⟩,effective_counter (F.eff.trans M.eff.symm) s]
#print axioms kFixed_equal_normalized
#print axioms kFinite_chart_independent
end AdS5CFT4.Gauge.TensorMomentum
