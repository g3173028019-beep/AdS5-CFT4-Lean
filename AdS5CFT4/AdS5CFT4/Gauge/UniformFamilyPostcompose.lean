import AdS5CFT4.Gauge.UniformFamilyOperator
/-! Bounded postcomposition on continuous parameter maps,
with the normed rather than merely compact-open interface. -/
noncomputable section
namespace AdS5CFT4.Gauge.UniformRadial
variable {K E F:Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
def familyPostLinear(L:E→L[ℂ]F):C(K,E)→ₗ[ℂ]C(K,F) where
  toFun f:=⟨fun q=>L (f q),L.continuous.comp f.continuous⟩
  map_add' f g:=by ext q; exact L.map_add (f q) (g q)
  map_smul' c f:=by ext q;exact L.map_smul c (f q)
theorem family_post_norm(L:E→L[ℂ]F)(f:C(K,E)):‖familyPostLinear L f‖≤‖L‖*‖f‖:=by
  apply (ContinuousMap.norm_le (familyPostLinear L f) (by positivity)).mpr
  intro q
  exact (L.le_opNorm (f q)).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f q) (norm_nonneg _))
def familyPostCLM(L:E→L[ℂ]F) := (familyPostLinear (K:=K) L).mkContinuous ‖L‖ (family_post_norm L)
theorem family_post_read(L:E→L[ℂ]F)(f:C(K,E))(q:K):familyPostCLM L f q=L (f q):=rfl
#print axioms family_post_norm
end AdS5CFT4.Gauge.UniformRadial
