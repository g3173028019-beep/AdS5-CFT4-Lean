import AdS5CFT4.SUSY.OneLoopIntegrated

/-! # Full Euclidean radial period from an integrable Kelvin-covariant graph
The statement keeps absolute radial integrability rather than using a
merely formal change of integration limits. -/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.BoxPeriod
open Localization.BoxRadial

theorem full_of_kelvin (f:ℝ→ℝ) (hi:Integrable f μ) (law:∀x:ℝ,1≤x → f x=(x^2)⁻¹*f x⁻¹) :
    IntegrableOn f (Ioi (0:ℝ)) ∧ (∫ x in Ioi (0:ℝ),f x)=2*∫ x,f x ∂μ := by
  have im:(fun x:ℝ↦x⁻¹) '' Ioo 0 1=Ioi 1 := by
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩;exact (one_lt_inv₀ h.1).mpr h.2
    · intro h;change 1<y at h;have yp:0<y:=zero_lt_one.trans h
      exact ⟨y⁻¹,⟨inv_pos.mpr yp,(inv_lt_one₀ yp).mpr h⟩,inv_inv y⟩
  have der(x:ℝ)(h:x∈Ioo (0:ℝ) 1):HasDerivWithinAt (fun r:ℝ↦r⁻¹) (-(x^2)⁻¹) (Ioo 0 1) x :=
    (hasDerivAt_inv h.1.ne').hasDerivWithinAt
  have pull (x:ℝ)(h:x∈Ioo (0:ℝ) 1):|-(x^2)⁻¹| • f x⁻¹=f x := by
    rw [law x⁻¹ ((one_lt_inv₀ h.1).mpr h.2).le,inv_inv,abs_neg,abs_of_nonneg (by positivity:0≤(x^2)⁻¹),smul_eq_mul]
    field_simp [h.1.ne']
  have ho : IntegrableOn f (Ioi (1:ℝ)) := by
    rw [←im,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo der inv_injective.injOn]
    exact hi.congr ((ae_restrict_mem measurableSet_Ioo).mono (fun x hx↦(pull x hx).symm))
  have out : ∫ x in Ioi (1:ℝ),f x=∫ x,f x ∂μ := by
    rw [←im,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der inv_injective.injOn]
    exact setIntegral_congr_fun measurableSet_Ioo pull
  have l : IntegrableOn f (Ioc (0:ℝ) 1) := by
    change Integrable f (volume.restrict _);rwa [←restrict_Ioo_eq_restrict_Ioc]
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact ⟨l.union ho,by rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi l ho,integral_Ioc_eq_integral_Ioo,out];ring⟩

#print axioms full_of_kelvin
end AdS5CFT4.SUSY.BoxPeriod
