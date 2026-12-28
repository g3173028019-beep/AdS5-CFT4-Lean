import AdS5CFT4.SUSY.BPSClusterJet
/-! Genuine quadratic opening of the gap of an initially shortened
isolated cluster under a differentiable physical nilpotent supercharge.
The leading effective charge q=P₀ Q' P₀ is itself nilpotent, and the
actual normalized matrix gap converges to {q,q†}. Merely assuming
smooth eigenvalues is unnecessary, including internal collisions. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma actual_normalized_square(F:ℝ→Mat J)(t:ℝ)(D:Mat J)(dF:HasDerivAt F D t)(Z:F t=0):
    Tendsto (fun s=>(((s-t)^2)⁻¹:ℝ) • (F s*F s)) (𝓝[≠] t) (𝓝 (D*D)):=by
  have T:=dF.tendsto_slope
  apply (T.mul T).congr'
  filter_upwards with s
  change slope F t s*slope F t s=_
  rw [slope_def_module,Z,sub_zero,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←pow_two,←inv_pow]

lemma actual_effective_dirac(Q D:Mat J)(r:ℝ)(S:star (zeroProjector Q r)=zeroProjector Q r):
    effectiveCharge Q (gapDirac D) r=gapDirac (effectiveCharge Q D r):=by
  unfold effectiveCharge gapDirac
  simp only [star_mul,S]
  noncomm_ring

theorem actual_cluster_quadratic_gap(Q:ℝ→Mat J)(t:ℝ)(D:Mat J)(dQ:HasDerivAt Q D t)
    (N:∀s,Q s*Q s=0)(r:ℝ)(hr:0<r)(G:contourFree (BPSGap (Q t)) 0 r)
    (Z:BPSGap (Q t)*zeroProjector (Q t) r=0):
    let q:=effectiveCharge (Q t) D r
    q*q=0 ∧ HasDerivAt (fun s=>projectedCharge (Q s) r) q t ∧
    Tendsto (fun s=>(((s-t)^2)⁻¹:ℝ) • (BPSGap (Q s)*zeroProjector (Q s) r))
      (𝓝[≠] t) (𝓝 (BPSGap q)):=by
  dsimp only
  let q:=effectiveCharge (Q t) D r
  let F:=fun s=>projectedCharge (Q s) r
  let A:=fun s=>projectedDirac (Q s) r
  obtain ⟨F',A',V⟩:=actual_projected_charge_jet Q t D dQ N r hr G Z
  have F₀:F t=0:=(gap_null_matrix _ _ Z).1
  have A₀:A t=0:=actual_gapDirac_null _ _ Z
  have B:=actual_normalized_square F t q F' F₀
  have W:(fun s:ℝ=>(((s-t)^2)⁻¹:ℝ) • (F s*F s))=ᶠ[𝓝[≠] t] (fun _=>0):=by
    filter_upwards [V.filter_mono nhdsWithin_le_nhds] with s hs
    change (((s-t)^2)⁻¹:ℝ) • (projectedCharge (Q s) r*projectedCharge (Q s) r)=0
    rw [hs.2.1,smul_zero]
  have Q0:q*q=0:=tendsto_nhds_unique B (tendsto_const_nhds.congr' W.symm)
  have S:star (zeroProjector (Q t) r)=zeroProjector (Q t) r:=
    actual_selfadjoint (actual_gap_hermitian (Q t)) 0 r hr
      ((physical_contour_free_iff (actual_gap_hermitian (Q t)) 0 r).mp G)
  have J:=actual_normalized_square A t _ A' A₀
  rw [actual_effective_dirac _ _ _ S,gap_dirac_square q Q0] at J
  refine ⟨Q0,F',J.congr' ?_⟩
  filter_upwards [V.filter_mono nhdsWithin_le_nhds] with s hs
  change (((s-t)^2)⁻¹:ℝ) • (projectedDirac (Q s) r*projectedDirac (Q s) r)=_
  rw [hs.2.2]

theorem actual_finite_shortening_opening(Q:ℝ→Mat J)(t:ℝ)(D:Mat J)(dQ:HasDerivAt Q D t)
    (N:∀s,Q s*Q s=0):
    ∃r>0,contourFree (BPSGap (Q t)) 0 r ∧
    BPSGap (Q t)*zeroProjector (Q t) r=0 ∧
    let q:=effectiveCharge (Q t) D r
    q*q=0 ∧ HasDerivAt (fun s=>projectedCharge (Q s) r) q t ∧
    Tendsto (fun s=>(((s-t)^2)⁻¹:ℝ) • (BPSGap (Q s)*zeroProjector (Q s) r))
      (𝓝[≠] t) (𝓝 (BPSGap q)):=by
  obtain ⟨r,hr,G,_,Z⟩:=actual_zero_cluster (actual_gap_hermitian (Q t))
  exact ⟨r,hr,G,Z,actual_cluster_quadratic_gap Q t D dQ N r hr G Z⟩

#print axioms actual_normalized_square
#print axioms actual_cluster_quadratic_gap
#print axioms actual_finite_shortening_opening
end AdS5CFT4.SUSY.Riesz
