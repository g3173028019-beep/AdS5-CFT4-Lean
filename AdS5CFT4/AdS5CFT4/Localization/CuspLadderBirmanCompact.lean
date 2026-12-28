import AdS5CFT4.Localization.CuspLadderBirmanOperator
/-! Compactness of the genuine infinite-dimensional measured
Birman–Schwinger operator. The kernel rows are totally bounded;
orthogonal projection onto their finite nets yields finite-rank
operator-norm approximants. No finite matrix is substituted for
the original integral equation. -/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal InnerProductSpace
namespace AdS5CFT4.Localization.LadderBirman
variable (μ:Measure ℝ) [IsProbabilityMeasure μ]

theorem row_totallyBounded(a:ℝ)(A:0<a):TotallyBounded (Set.range (row μ a)):=by
  apply Metric.totallyBounded_iff.2
  intro ε E
  have Top:∀ᶠx:ℝ in atTop,row μ a x∈ball 0 ε:=(row_atTop μ a A).eventually (ball_mem_nhds _ E)
  have Bot:∀ᶠx:ℝ in atBot,row μ a x∈ball 0 ε:=(row_atBot μ a A).eventually (ball_mem_nhds _ E)
  rcases eventually_atTop.1 Top with ⟨h,H⟩
  rcases eventually_atBot.1 Bot with ⟨l,L⟩
  have C:IsCompact ((row μ a) '' Icc l h):=isCompact_Icc.image (row_cont μ a)
  rcases Metric.totallyBounded_iff.1 C.totallyBounded ε E with ⟨s,S,U⟩
  refine ⟨insert 0 s,S.insert _,?_⟩
  rintro _ ⟨x,rfl⟩
  by_cases X:l≤x
  · by_cases Y:x≤h
    · have M:row μ a x∈(row μ a) '' Icc l h:=⟨x,⟨X,Y⟩,rfl⟩
      have W:=U M
      simp only [mem_iUnion] at W ⊢
      rcases W with ⟨c,C,V⟩
      exact ⟨c,mem_insert_of_mem _ C,V⟩
    · have W:=H x (le_of_lt (lt_of_not_ge Y))
      simp only [mem_iUnion]
      exact ⟨0,mem_insert _ _,W⟩
  · have W:=L x (le_of_lt (lt_of_not_ge X))
    simp only [mem_iUnion]
    exact ⟨0,mem_insert _ _,W⟩

lemma projected_row_error(a:ℝ)(P:Submodule ℝ (Hilbert μ))[P.HasOrthogonalProjection]
    {ε:ℝ}(E:∀x:ℝ,‖row μ a x-P.starProjection (row μ a x)‖≤ε)
    (f:Hilbert μ)(x:ℝ):
    ‖action μ a f x-action μ a (P.starProjection f) x‖≤ε*‖f‖:=by
  unfold action
  rw [←P.inner_starProjection_left_eq_right,←inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (E x) (norm_nonneg _))

lemma projected_operator_error(a:ℝ)(P:Submodule ℝ (Hilbert μ))[P.HasOrthogonalProjection]
    {ε:ℝ}(E:0≤ε)(H:∀x:ℝ,‖row μ a x-P.starProjection (row μ a x)‖≤ε):
    ‖operator μ a-(operator μ a).comp P.starProjection‖≤ε:=by
  apply ContinuousLinearMap.opNorm_le_bound _ E
  intro f
  change ‖operator μ a f-operator μ a (P.starProjection f)‖≤ε*‖f‖
  apply prob_norm_bound μ _ _ (mul_nonneg E (norm_nonneg _))
  filter_upwards [Lp.coeFn_sub (operator μ a f) (operator μ a (P.starProjection f)),
    operator_ae μ a f,operator_ae μ a (P.starProjection f)] with x X F G
  rw [X]
  simp only [Pi.sub_apply,F,G]
  exact projected_row_error μ a P H f x

theorem operator_compact(a:ℝ)(A:0<a):IsCompactOperator (operator μ a):=by
  let S:Set (Hilbert μ→L[ℝ]Hilbert μ):={T|IsCompactOperator T}
  have C:IsClosed S:=isClosed_setOfPred_isCompactOperator
  change operator μ a∈S
  rw [←C.closure_eq]
  apply Metric.mem_closure_iff.2
  intro ε E
  rcases Metric.totallyBounded_iff.1 (row_totallyBounded μ a A) (ε/2) (by linarith) with ⟨t,T,H⟩
  let P:Submodule ℝ (Hilbert μ):=Submodule.span ℝ t
  letI : FiniteDimensional ℝ P:=FiniteDimensional.span_of_finite ℝ T
  letI : P.HasOrthogonalProjection:=by infer_instance
  let U:Hilbert μ→L[ℝ]Hilbert μ:=(operator μ a).comp P.starProjection
  have K:IsCompactOperator (P.orthogonalProjectionOnto:Hilbert μ→L[ℝ]P):=
    isCompactOperator_of_locallyCompactSpace_dom _
  have V:IsCompactOperator U:=by
    change IsCompactOperator (fun f=>operator μ a (P.starProjection f))
    exact K.clm_comp ((operator μ a).comp P.subtypeL)
  have B(x:ℝ):‖row μ a x-P.starProjection (row μ a x)‖≤ε/2:=by
    have W:=H (show row μ a x∈Set.range (row μ a) from ⟨x,rfl⟩)
    simp only [mem_iUnion] at W
    rcases W with ⟨c,C,D⟩
    have Q:c∈P:=Submodule.subset_span C
    have L:=Metric.infDist_le_dist_of_mem (x:=row μ a x) Q
    rw [←P.dist_starProjection_eq_infDist,dist_eq_norm] at L
    exact L.trans (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp D).le)
  have R:=projected_operator_error μ a P (show 0≤ε/2 by linarith) B
  refine ⟨U,V,?_⟩
  rw [dist_eq_norm]
  exact R.trans_lt (by linarith)

#print axioms row_totallyBounded
#print axioms operator_compact
end AdS5CFT4.Localization.LadderBirman
