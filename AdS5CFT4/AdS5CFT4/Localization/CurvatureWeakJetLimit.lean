import AdS5CFT4.Localization.CurvatureWeakJetAnalysis
/-! The actual uniform contour limit after the two measured
lower-order coefficients vanish; continuous remainders on
the compact physical circle domain justify the operation. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (circle2 circle2_support circle_int)
open AdS5CFT4.Localization.SchurGas (circle)

lemma near_radius {r:ℝ}(R:0<r):∀ᶠ g:ℝ in 𝓝[>] (0:ℝ),g∈Icc (-r) r:=
  mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (neg_lt_zero.mpr R) R)

lemma compact_bound {r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}(F:Expansion r f a b c):
    ∃M:ℝ,∀q∈compactDomain r,‖F.rem q.1 q.2‖≤M:=by
  have C:ContinuousOn (fun q:T=>‖F.rem q.1 q.2‖) (compactDomain r):=
    F.rem_cont.norm.mono (fun p P=>⟨P.1,mem_univ _⟩)
  have K:IsCompact (compactDomain r):=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M,E⟩:=(K.image_of_continuousOn C).bddAbove
  exact ⟨M,fun q Q=>E (Set.mem_image_of_mem _ Q)⟩

lemma slice_cont {r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}(F:Expansion r f a b c)
    (g:ℝ)(G:g∈Icc (-r) r):Continuous (F.rem g):=by
  have M:Continuous (fun p:Point=>(g,p)):=continuous_const.prodMk continuous_id
  have C:=ContinuousOn.comp' (g:=fun q:T=>F.rem q.1 q.2)
    (f:=fun p:Point=>(g,p)) (s:=univ) F.rem_cont
    M.continuousOn (fun _ _=>⟨G,mem_univ _⟩)
  exact continuousOn_univ.mp C

lemma point_cont {r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}(F:Expansion r f a b c)
    (R:0<r)(p:Point):ContinuousAt (fun g:ℝ=>F.rem g p) 0:=by
  have M:Continuous (fun g:ℝ=>(g,p)):=continuous_id.prodMk continuous_const
  have C:=ContinuousOn.comp' (g:=fun q:T=>F.rem q.1 q.2)
    (f:=fun g:ℝ=>(g,p)) (s:=Icc (-r) r) F.rem_cont
    M.continuousOn (fun g G=>⟨G,mem_univ _⟩)
  exact (C 0 ⟨(neg_lt_zero.mpr R).le,R.le⟩).continuousAt
    (Icc_mem_nhds (neg_lt_zero.mpr R) R)

theorem actual_rem_limit {r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}
    (F:Expansion r f a b c)(R:0<r):
    Tendsto (fun g:ℝ=>∫p,F.rem g p ∂circle2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:Tendsto (fun g:ℝ=>∫p,F.rem g p ∂circle2) (𝓝[>] (0:ℝ))
      (𝓝 (∫p,F.rem 0 p ∂circle2)):=by
    obtain ⟨M,H⟩:=compact_bound F
    apply tendsto_integral_filter_of_dominated_convergence (μ:=circle2) (bound:=fun _=>M)
    · filter_upwards [near_radius R] with g G
      exact (slice_cont F g G).aestronglyMeasurable
    · filter_upwards [near_radius R] with g G
      filter_upwards [circle2_support] with p P
      exact H (g,p) ⟨G,P⟩
    · unfold circle2;exact integrable_const _
    · exact Eventually.of_forall (fun p=>(point_cont F R p).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [F.rem_zero,integral_zero] using H

lemma circle_integrable {a:Point→ℂ}(A:Continuous a):Integrable a circle2:=by
  unfold circle2 circle
  rw [Measure.prod_restrict]
  exact IntegrableOn.mono_set (A.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem actual_second_limit {r:ℝ}{f:ℝ→Point→ℂ}{a b c:Point→ℂ}
    (F:Expansion r f a b c)(R:0<r)
    (A:(∫p,a p ∂circle2)=0)(B:(∫p,b p ∂circle2)=0):
    Tendsto (fun g:ℝ=>(∫p,f g p ∂circle2)/(g:ℂ)^2) (𝓝[>] (0:ℝ))
      (𝓝 (∫p,c p ∂circle2)):=by
  have H:=(actual_rem_limit F R).const_add (∫p,c p ∂circle2)
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [near_radius R,self_mem_nhdsWithin] with g G Pos
  have Gn:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (show 0<g from Pos).ne'
  have IA:=circle_integrable F.a_cont
  have IB:Integrable (fun p:Point=>(g:ℂ)*b p) circle2:=(circle_integrable F.b_cont).const_mul _
  have IC:=circle_integrable F.c_cont
  have IR:=circle_integrable (slice_cont F g G)
  have IAB:Integrable (fun p:Point=>a p+(g:ℂ)*b p) circle2:=IA.add IB
  have ICR:Integrable (fun p:Point=>c p+F.rem g p) circle2:=IC.add IR
  rw [show f g=(fun p=>a p+(g:ℂ)*b p+(g:ℂ)^2*(c p+F.rem g p)) by funext p;exact F.identity g G p,
    integral_add IAB (ICR.const_mul _),integral_add IA IB,integral_const_mul,integral_const_mul,
    integral_add IC IR,A,B,mul_zero,add_zero,zero_add]
  field_simp [Gn]

#print axioms actual_rem_limit
#print axioms actual_second_limit
end AdS5CFT4.Localization.CurvatureWeakJet
