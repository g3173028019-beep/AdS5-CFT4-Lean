import AdS5CFT4.Perturbative.BESCuspEvenSource

/-! Actual positive squared feature residual for the physical BES
zero-source column. No positivity is imposed on the full non-symmetric
dressed kernel. All moments are the original thermally integrated
Bessel even features; all feature integrals are genuine finite measures. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

def evenMoment(g:ℝ)(f:H):ℝ→ℝ:=featureMoment (evenFeature g) f

theorem literal_feature(g t s:ℝ):
    (evenKernel g).run t s=∫r,evenFeature g r t*evenFeature g r s ∂featureMeasure:=by
  rw [feature_integral]
  unfold evenKernel evenFeature K0
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem moment_readout(g:ℝ)(f:H):
    ⟪evenForcing g,f⟫_ℝ=∫r,evenMoment g f r ∂featureMeasure:=by
  rw [readout_inner,feature_apply (evenKernel g) (evenFeature g) (even_cont g)
    (fun r t=>bessel0_bound _) (literal_feature g)]
  simp [evenFeature,bessel0_zero,evenMoment]

theorem moment_gram(g:ℝ)(f:H):
    ⟪HOp (evenKernel g) f,f⟫_ℝ=∫r,(evenMoment g f r)^2 ∂featureMeasure:=
  feature_gram (evenKernel g) (evenFeature g) (even_cont g) (fun r t=>bessel0_bound _)
    (literal_feature g) f

theorem moment_cont(g:ℝ)(f:H):Continuous (evenMoment g f):=
  featureMoment_cont (evenFeature g) (even_cont g) (fun r t=>bessel0_bound _) f

theorem moment_abs_bound(g:ℝ)(f:H)(r:ℝ):|evenMoment g f r|≤massHalf*‖f‖:=
  featureMoment_bound (evenFeature g) (fun r t=>bessel0_bound _) f r

theorem moment_integrable(g:ℝ)(f:H):Integrable (evenMoment g f) featureMeasure:=by
  apply (integrable_const (μ:=featureMeasure) (massHalf*‖f‖)).mono'
    (moment_cont g f).aestronglyMeasurable
  exact ae_of_all _ (fun r=>by rw [Real.norm_eq_abs];exact moment_abs_bound g f r)

theorem moment_sq_integrable(g:ℝ)(f:H):Integrable (fun r=>(evenMoment g f r)^2) featureMeasure:=by
  apply (integrable_const (μ:=featureMeasure) ((massHalf*‖f‖)^2)).mono'
    ((moment_cont g f).pow 2).aestronglyMeasurable
  apply ae_of_all _
  intro r
  rw [Real.norm_eq_abs,Pi.pow_apply,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (moment_abs_bound g f r) 2

theorem feature_one_integral:(∫r,(1:ℝ) ∂featureMeasure)=1/2:=by
  rw [feature_integral]
  simp

theorem literal_residual(g c:ℝ)(f:H):
    (∫r,(1-c*evenMoment g f r)^2 ∂featureMeasure)=
      1/2-2*c*⟪evenForcing g,f⟫_ℝ+c^2*⟪HOp (evenKernel g) f,f⟫_ℝ:=by
  have A:=integrable_const (μ:=featureMeasure) (1:ℝ)
  have B:Integrable (fun r=>2*c*evenMoment g f r) featureMeasure:=
    (moment_integrable g f).const_mul (2*c)
  have C:Integrable (fun r=>c^2*(evenMoment g f r)^2) featureMeasure:=
    (moment_sq_integrable g f).const_mul (c^2)
  have E:(fun r=>(1-c*evenMoment g f r)^2)=
      (fun r=>(1-2*c*evenMoment g f r)+c^2*(evenMoment g f r)^2):=by
    funext r
    ring
  rw [E]
  have J:=integral_add (A.sub B) C
  have T:=integral_sub A B
  simp only [Pi.add_apply,Pi.sub_apply] at J T
  rw [J,T,integral_const_mul,integral_const_mul,feature_one_integral,
    ←moment_readout,←moment_gram]

theorem residual_nonnegative(g c:ℝ)(f:H):
    0≤1/2-2*c*⟪evenForcing g,f⟫_ℝ+c^2*⟪HOp (evenKernel g) f,f⟫_ℝ:=by
  rw [←literal_residual]
  exact integral_nonneg (fun _=>sq_nonneg _)

#print axioms literal_residual
#print axioms residual_nonnegative
end AdS5CFT4.Perturbative.BES.Cusp
