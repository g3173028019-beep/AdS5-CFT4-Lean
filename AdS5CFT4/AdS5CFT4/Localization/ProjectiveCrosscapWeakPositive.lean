import AdS5CFT4.Localization.ProjectiveCrosscapOriginal
import AdS5CFT4.Localization.InverseGapRegularAE
/-! The leading coefficient of every actual holonomy sector in
the weak-coupling limit is strictly positive after stripping its
eta phase. No cancellation can occur within a single sector. -/
open MeasureTheory Real Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ProjectiveCrosscap
open WallRootLimit (rootProd)
theorem zero_weight_bound {n:ℕ}(m:Fin n→Bool)(x:cartan n):
    weakWeight 0 m x≤cap n x:=by
  have H:Tendsto (fun σ:ℝ↦weakWeight σ m x) (𝓝[>] (0:ℝ)) (𝓝 (weakWeight 0 m x)):=
    (weight_contScale m x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto H
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with σ S T
  exact weak_bound S T.le m x
theorem zero_I {n:ℕ}(m:Fin n→Bool):Integrable (weakWeight 0 m) (gaussianCartan n):=by
  apply (capI n).mono' (weight_contX 0 m).aestronglyMeasurable
  apply ae_of_all;intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (weak_nonneg 0 m x)]
  exact zero_weight_bound m x
theorem zero_posPoint {n:ℕ}(m:Fin n→Bool){x:cartan n}(X:Function.Injective x):
    0<weakWeight 0 m x:=by
  unfold weakWeight
  apply mul_pos
  · unfold qFactor rootProd
    exact prod_pos (fun i _↦prod_pos (fun j _↦q_pos _))
  · unfold rootProd
    apply prod_pos;intro i _;apply prod_pos;intro j J
    have H:i<j:=(mem_filter.mp J).2
    change 0<rootScaled 0 (x j-x i) (m j) (m i)
    unfold rootScaled
    by_cases E:m j=m i
    · rw [if_pos E,same_zero]
      apply sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero _)
      exact sub_ne_zero.mpr (fun K↦H.ne (X K).symm)
    · simp [E]
theorem zero_measure_pos {n:ℕ}(m:Fin n→Bool):
    0<(∫x,weakWeight 0 m x ∂gaussianCartan n):=by
  apply (integral_pos_iff_support_of_nonneg (weak_nonneg 0 m) (zero_I m)).mpr
  have E:∀ᵐx:cartan n ∂gaussianCartan n,x∈Function.support (weakWeight 0 m):=
      (InverseGap.regular_ae n).mono fun x X↦(zero_posPoint m X).ne'
  have F:Function.support (weakWeight 0 m)=ᵐ[gaussianCartan n] Set.univ:=
    E.mono (fun _ H↦by simp [H])
  rw [measure_congr F]
  simp
theorem weak_coeff_pos {n:ℕ}(m:Fin n→Bool):
    0<BoundaryNeumann.sqrtTwoPi^n*(∫x,weakWeight 0 m x ∂gaussianCartan n):=
  mul_pos (pow_pos BoundaryNeumann.sqtpPos _) (zero_measure_pos m)
#print axioms weak_coeff_pos
end AdS5CFT4.Localization.ProjectiveCrosscap
