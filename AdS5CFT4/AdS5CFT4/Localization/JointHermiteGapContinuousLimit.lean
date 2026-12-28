import AdS5CFT4.Localization.JointHermiteGapPolynomialLimit
import AdS5CFT4.Localization.PlanarGapEnvelope
/-! # True continuous, quadratically bounded gap observables at planar rank
Use global polynomial bounds, not a fictitious compact support at
finite rank. Only the limiting genuine semicircle convolution has
compact support; its envelope width is made arbitrarily small.
-/
noncomputable section
open Real MeasureTheory Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.JointHermite

theorem scaled_gap_test(N:ℕ)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0 ≤ C)
    (H:∀z,|g z|≤C*(1+z^2)):
    jointAdmissible N (fun p↦g (scaledGap N p)):=by
  have D:∀z:ℝ,|g (scale N*z)|≤(C*(1+scale N^2))*(1+z^2):=by
    intro z
    apply (H _).trans
    rw [mul_pow,mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ C0
    nlinarith only [sq_nonneg (scale N),sq_nonneg z]
  exact gap_admissible N (fun z↦g (scale N*z)) (M.comp (measurable_const.mul measurable_id))
    (by positivity) D

theorem gap_quad_L1(N:ℕ)(g:ℝ→ℝ)(G:Measurable g){C:ℝ}(C0:0 ≤ C)
    (H:∀z,|g z|≤C*(1+z^2)):
    Integrable (fun p:ℝ×ℝ↦g (scaledGap N p)*pairKernel N p.1 p.2) plane:=
  joint_product_integrable N _ (scaled_gap_test N g G C0 H)

theorem planar_quad_L1(g:ℝ→ℝ)(G:Measurable g){C:ℝ}(C0:0 ≤ C)
    (H:∀z,|g z|≤C*(1+z^2)):
    Integrable (fun p:ℝ×ℝ↦g (p.1-p.2)) PlanarGap.plane:=by
  apply (integrable_const (17*C)).mono' (G.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  filter_upwards [PlanarGap.gap_support] with p hp
  change ‖g (p.1-p.2)‖≤17*C
  rw [Real.norm_eq_abs]
  apply (H _).trans
  have B:(p.1-p.2)^2≤16:=by
    have A:=pow_le_pow_left₀ (abs_nonneg (p.1-p.2)) hp 2
    norm_num [sq_abs] at A;exact A
  nlinarith only [mul_nonneg C0 (sub_nonneg.mpr B)]

theorem gap_average_mono(N:ℕ)(f g:ℝ→ℝ)
    (F:Integrable (fun p:ℝ×ℝ↦f (scaledGap N p)*pairKernel N p.1 p.2) plane)
    (G:Integrable (fun p:ℝ×ℝ↦g (scaledGap N p)*pairKernel N p.1 p.2) plane)
    (D:∀z,f z≤g z):gapAverage N f≤gapAverage N g:=by
  unfold gapAverage
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply integral_mono F G
  intro p
  exact mul_le_mul_of_nonneg_right (D _) (pair_nonnegative _ _ _)

theorem planar_average_mono(f g:ℝ→ℝ)
    (F:Integrable (fun p:ℝ×ℝ↦f (p.1-p.2)) PlanarGap.plane)
    (G:Integrable (fun p:ℝ×ℝ↦g (p.1-p.2)) PlanarGap.plane)
    (D:∀z,f z≤g z):PlanarGap.average f≤PlanarGap.average g:=
  integral_mono F G (fun p↦D _)

theorem planar_envelope_width(p q:ℝ[X]){ε:ℝ}(D:∀z,|z|≤4→q.eval z-p.eval z≤4*ε):
    PlanarGap.average q.eval-PlanarGap.average p.eval≤4*ε:=by
  have P:=planar_polynomial_L1 p
  have Q:=planar_polynomial_L1 q
  have H:=integral_mono_ae (Q.sub P) (integrable_const (4*ε))
    (PlanarGap.gap_support.mono (fun z hz↦D _ hz))
  rw [integral_sub' Q P] at H
  simpa [PlanarGap.average] using H

theorem gap_continuous_limit(g:ℝ→ℝ)(G:Continuous g){C:ℝ}(C0:0 ≤ C)
    (H:∀z,|g z|≤C*(1+z^2)):
    Tendsto (fun n:ℕ↦gapAverage (n+2) g) atTop (𝓝 (PlanarGap.average g)):=by
  rw [Metric.tendsto_nhds]
  intro ε E
  obtain ⟨p,q,D,W⟩:=PlanarGap.quadratic_envelope g G C0 H (by positivity:0 < ε/8)
  have L:=planar_average_mono p.eval g (planar_polynomial_L1 p)
    (planar_quad_L1 g G.measurable C0 H) (fun z↦(D z).1)
  have R:=planar_average_mono g q.eval (planar_quad_L1 g G.measurable C0 H)
    (planar_polynomial_L1 q) (fun z↦(D z).2)
  have U:=planar_envelope_width p q W
  have P:=Metric.tendsto_nhds.mp (gap_polynomial_limit p) (ε/4) (by positivity)
  have Q:=Metric.tendsto_nhds.mp (gap_polynomial_limit q) (ε/4) (by positivity)
  filter_upwards [P,Q] with n hp hq
  rw [Real.dist_eq] at hp hq ⊢
  have A:=abs_lt.mp hp
  have B:=abs_lt.mp hq
  have S:=gap_average_mono (n+2) p.eval g (gap_polynomial_L1 _ p)
    (gap_quad_L1 _ g G.measurable C0 H) (fun z↦(D z).1)
  have T:=gap_average_mono (n+2) g q.eval (gap_quad_L1 _ g G.measurable C0 H)
    (gap_polynomial_L1 _ q) (fun z↦(D z).2)
  exact abs_lt.2 ⟨by linarith,by linarith⟩
#print axioms gap_quad_L1
#print axioms gap_continuous_limit
end AdS5CFT4.Localization.JointHermite
