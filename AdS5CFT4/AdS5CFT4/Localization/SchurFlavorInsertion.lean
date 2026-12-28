import AdS5CFT4.Localization.SchurFlavorResidue
/-! # Actual bounded holonomy insertion at the scalar pole
The normalized original Schur measure converges against every
bounded measurable test to the independent flat angle measure,
not to the undeformed Haar Vandermonde. No assumption that the
test is an exponential or a polynomial is needed.
-/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.SchurFlavor
open SchurGas
def relativeInsertion{N:ℕ}(q z:ℝ)(f:(Fin N→ℝ)→ℂ):ℂ:=
    (∫x,((normalizedIntegrand q z x:ℝ):ℂ)*f x ∂angles N)/
      ((∫x:Fin N→ℝ,normalizedIntegrand q z x ∂angles N:ℝ):ℂ)
theorem bounded_insertion_limit{N:ℕ}{q:ℝ}(Q:0<q)(Q1:q<1)
    (f:(Fin N→ℝ)→ℂ)(F:Measurable f)(C:ℝ)(C0:0≤C)(B:∀x,‖f x‖≤C):
    Tendsto (fun z:ℝ↦∫x,((normalizedIntegrand q z x:ℝ):ℂ)*f x ∂angles N)
      (𝓝[<] 1) (𝓝 (∫x,f x ∂angles N)):=by
  let r:ℝ:=(q+1)/2
  have R:q<r:=by unfold r;linarith
  have R1:r<1:=by unfold r;linarith
  have A:∀ᵐx:Fin N→ℝ ∂angles N,∀e∈pairs N,rootAngle x e.1 e.2≠1:=by
    have H(e:Fin N×Fin N):∀ᵐx:Fin N→ℝ ∂angles N,e∈pairs N→ rootAngle x e.1 e.2≠1:=by
      by_cases E:e∈pairs N
      · exact (actual_root_noncollision _ _ (Finset.mem_filter.mp E).2.ne).mono (fun _ K _↦K)
      · exact Eventually.of_forall (fun _ H↦False.elim (E H))
    exact ae_all_iff.2 H
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall (fun z↦((Complex.measurable_ofReal.comp (normalized_meas q z)).mul F).aestronglyMeasurable)
  · refine ⟨Real.exp (logUniform N q r)*(r⁻¹)^((pairs N).card)*C,?_⟩
    filter_upwards [left_eventually R1,self_mem_nhdsWithin] with z Z Z1
    exact Eventually.of_forall (fun x↦by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul (normalized_bound Q R Z.1 Z1 x) (B x) (norm_nonneg _) (by positivity))
  · refine A.mono (fun x H↦?_)
    have J:=Complex.continuous_ofReal.continuousAt.tendsto.comp (normalized_point_limit Q Q1 x H)
    have K:=J.mul_const (f x)
    simpa only [Function.comp_apply,Complex.ofReal_one,one_mul] using K
theorem relative_insertion_limit{N:ℕ}{q:ℝ}(Q:0<q)(Q1:q<1)
    (f:(Fin N→ℝ)→ℂ)(F:Measurable f)(C:ℝ)(C0:0≤C)(B:∀x,‖f x‖≤C):
    Tendsto (fun z:ℝ↦relativeInsertion q z f) (𝓝[<] 1) (𝓝 (∫x,f x ∂angles N)):=by
  have H:=bounded_insertion_limit Q Q1 f F C C0 B
  have J:=Complex.continuous_ofReal.continuousAt.tendsto.comp (normalized_integral_limit Q Q1 N)
  have K:=H.div J (by norm_num)
  unfold relativeInsertion
  change Tendsto ((fun z:ℝ↦∫x,((normalizedIntegrand q z x:ℝ):ℂ)*f x ∂angles N)/
    (Complex.ofReal ∘ fun z:ℝ↦∫x:Fin N→ℝ,normalizedIntegrand q z x ∂angles N)) (𝓝[<] 1) (𝓝 (∫x,f x ∂angles N))
  simpa only [Complex.ofReal_one,div_one] using K
#print axioms bounded_insertion_limit
#print axioms relative_insertion_limit
end AdS5CFT4.Localization.SchurFlavor
