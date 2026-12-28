import AdS5CFT4.Gauge.ShearComplexFixedResponse
/-! Fixed and adaptive matches give the same physical solution and
finite boundary coefficient: common actual UV subleading term,
canonical leading power, and damped IR imply Dirichlet uniqueness. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Real Complex Set Filter RealFrequency
open scoped Topology
theorem normal_boundaryDataC {q:ℂ} {h:0<q.re} (M:ComplexMatching q h):
    BoundaryDataC q (normalizedC M):=by
  let B:=cBand q h
  have n:=complex_source_ne M
  have F:=((boundary_sourceC2 M).comp (uv_ratio_filter B)).const_mul M.a⁻¹
  have E:=((boundary_canon2C M).comp (uv_ratio_filter B)).const_mul M.a⁻¹
  have e:M.a⁻¹*(M.a*alphaC q)=alphaC q:=by field_simp [n]
  have ee:M.a⁻¹*(M.a*2*alphaC q)=2*alphaC q:=by field_simp [n]
  rw [e] at F;rw [ee] at E
  obtain ⟨A,D⟩:=horizonC_decay h M
  refine ⟨?_,?_,?_,?_⟩
  · apply F.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s (p:0<s) t
    have r:us B (s/B.a)=s:=by unfold us;field_simp [(band_a_pos B).ne']
    unfold normalizedC globalFieldC uvChartC;rw [if_pos t.le]
    simp only [Function.comp_apply,Prod.smul_fst,smul_eq_mul]
    dsimp only [B] at r ⊢
    rw [r]
    field_simp [n,ofReal_ne_zero.mpr p.ne'] <;>ring
  · apply E.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s t
    have r:us B (s/B.a)=s:=by unfold us;field_simp [(band_a_pos B).ne']
    unfold normalizedC globalFieldC uvChartC;rw [if_pos t.le]
    simp only [Function.comp_apply,Prod.smul_snd,smul_eq_mul]
    dsimp only [B] at r ⊢
    rw [r];ring
  · have E:=A.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E
  · have E:=D.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E
theorem fixed_boundaryDataC {q:ℂ} {K:FixedJost q} (M:FixedMatch q K):
    BoundaryDataC q (fixedNormalized M):=by
  let B:=K.band
  have n:=fixedSource_ne M
  have F:=((fixedBoundary_source2 M).comp (uv_ratio_filter B)).const_mul M.a⁻¹
  have E:=((fixedBoundary_canon2 M).comp (uv_ratio_filter B)).const_mul M.a⁻¹
  have e:M.a⁻¹*(M.a*alphaC q)=alphaC q:=by field_simp [n]
  have ee:M.a⁻¹*(M.a*2*alphaC q)=2*alphaC q:=by field_simp [n]
  rw [e] at F;rw [ee] at E
  obtain ⟨A,D⟩:=fixedHorizon_decay M
  refine ⟨?_,?_,?_,?_⟩
  · apply F.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s (p:0<s) t
    have r:us B (s/B.a)=s:=by unfold us;field_simp [(band_a_pos B).ne']
    unfold fixedNormalized fixedGlobalField fixedUVChart;rw [if_pos t.le]
    simp only [Function.comp_apply,Prod.smul_fst,smul_eq_mul]
    dsimp only [B] at r ⊢
    rw [r]
    field_simp [n,ofReal_ne_zero.mpr p.ne'] <;>ring
  · apply E.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos B))] with s t
    have r:us B (s/B.a)=s:=by unfold us;field_simp [(band_a_pos B).ne']
    unfold fixedNormalized fixedGlobalField fixedUVChart;rw [if_pos t.le]
    simp only [Function.comp_apply,Prod.smul_snd,smul_eq_mul]
    dsimp only [B] at r ⊢
    rw [r];ring
  · have E:=A.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E
  · have E:=D.const_mul M.a⁻¹;simp only [mul_zero] at E;exact E
theorem fixed_equal_normalized {q:ℂ} {K:FixedJost q} (F:FixedMatch q K) (M:ComplexMatching q K.pos):
    ∀s∈exterior,fixedNormalized F s=normalizedC M s:=
  complex_dirichlet_unique K.pos (fixedNormalized_row F) (normalizedC_row M) (fixed_boundaryDataC F) (normal_boundaryDataC M)
theorem finite_response_chart_independent {q:ℂ} {K:FixedJost q} (F:FixedMatch q K) (M:ComplexMatching q K.pos):
    betaC q+4*F.b/F.a=betaC q+4*M.b/M.a:=by
  have A:=fixed_finite_response F
  have B:=complex_finite_response M
  have E:=fixed_equal_normalized F M
  apply tendsto_nhds_unique _ B
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with s (u:0<s) v
  rw [E s ⟨u,v⟩]
#print axioms finite_response_chart_independent
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

