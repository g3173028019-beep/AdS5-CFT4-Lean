import Mathlib
/-! Genuine triangular Fubini on a finite interval for continuous
ordered two-variable kernels. This avoids assigning ordering factors
or exchanging divergent propagator integrals. -/
noncomputable section
open Real MeasureTheory Set intervalIntegral
namespace AdS5CFT4.Localization.CircleLadder
theorem triangle_swap (f:ℝ×ℝ→ℝ)(C:Continuous f){a b:ℝ}(AB:a≤b):
    (∫x in a..b,∫y in a..x,f (x,y))=(∫y in a..b,∫x in y..b,f (x,y)):=by
  let μ:=volume.restrict (Ioc a b)
  let mask := {p:ℝ×ℝ|p.2≤p.1}
  have M:MeasurableSet mask:=measurableSet_le measurable_snd measurable_fst
  let g:=mask.indicator f
  have I0:Integrable f (μ.prod μ):=by
    unfold μ
    rw [Measure.prod_restrict]
    exact (C.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have I:Integrable g (μ.prod μ):=I0.indicator M
  have H:=integral_integral_swap (f:=fun x y↦g (x,y)) I
  have A(x:ℝ)(X:x∈Ioc a b):
      (∫y,g (x,y) ∂μ)=∫y in a..x,f (x,y):=by
    have E:(fun y↦g (x,y))=(Iic x).indicator (fun y↦f (x,y)):=by
      funext y;rfl
    rw [E,MeasureTheory.integral_indicator measurableSet_Iic]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioc_of_le X.2,integral_of_le X.1.le]
  have B(y:ℝ)(Y:y∈Ioc a b):
      (∫x,g (x,y) ∂μ)=∫x in y..b,f (x,y):=by
    have E:(fun x↦g (x,y))=(Ici y).indicator (fun x↦f (x,y)):=by
      funext x;rfl
    rw [E,MeasureTheory.integral_indicator measurableSet_Ici]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ici]
    have J:Ici y∩Ioc a b=Icc y b:=by
      ext x;constructor
      · rintro ⟨X,X'⟩;exact ⟨X,X'.2⟩
      · intro X;exact ⟨X.1,lt_of_lt_of_le Y.1 X.1,X.2⟩
    rw [J,integral_Icc_eq_integral_Ioc,integral_of_le Y.2]
  rw [integral_of_le AB,integral_of_le AB]
  calc
    _=(∫x,∫y,g (x,y) ∂μ ∂μ):=by
      unfold μ
      apply setIntegral_congr_fun measurableSet_Ioc
      exact fun x X↦(A x X).symm
    _=(∫y,∫x,g (x,y) ∂μ ∂μ):=H
    _=_:=by
      unfold μ
      apply setIntegral_congr_fun measurableSet_Ioc
      exact B
#print axioms triangle_swap
end AdS5CFT4.Localization.CircleLadder
