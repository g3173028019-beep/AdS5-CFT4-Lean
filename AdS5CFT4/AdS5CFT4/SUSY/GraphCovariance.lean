import AdS5CFT4.SUSY.IntegratedPermutations

/-! # Absolute convergence is preserved by external-channel permutations
Tonelli and two scalar positive Jacobians transport the actual L¹ norm.
No hidden exchange of conditionally convergent signed integrals. -/
open MeasureTheory Set Real ENNReal
open scoped ENNReal
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedFrame

def MGraph (F:Graph) := Measurable (Function.uncurry F)
theorem meas_sw {F:Graph}(M:MGraph F) : MGraph (sw F) := M.comp measurable_swap
theorem meas_iv {F:Graph}(M:MGraph F) : MGraph (iv F) := by
  have h:Measurable (fun x:ℝ×ℝ↦(x.1/x.2,x.2⁻¹)) := by fun_prop
  exact measurable_snd.inv.mul (M.comp h)
theorem meas_pair {F:Graph}(M:MGraph F) : Measurable (pair F) := by
  have h:Measurable (fun x:ℝ×ℝ↦K x.2 x.1) := by unfold K disc;fun_prop
  exact h.mul (M.comp measurable_swap)

theorem inv_density {F:Graph}{v:ℝ}(V:0<v)(u:ℝ) :
    pair (iv F) (v,u)=(v^3)⁻¹*pair F (v⁻¹,u/v) := by
  unfold pair iv;rw [K_inv u v V];field_simp <;> ring

theorem positive_jac (H:ℝ→ℝ→ℝ≥0∞) : (∫⁻ v,∫⁻ u,ENNReal.ofReal ((v^3)⁻¹)*H v⁻¹ (u/v) ∂half ∂half)=
      ∫⁻ v,∫⁻ u,H v u ∂half ∂half := by
  have im : (fun x:ℝ↦x⁻¹) '' Ioi 0=Ioi 0 := by
    ext x;constructor
    · rintro ⟨a,ha,rfl⟩;exact inv_pos.mpr (mem_Ioi.mp ha)
    · intro hx;exact ⟨x⁻¹,inv_pos.mpr (mem_Ioi.mp hx),inv_inv x⟩
  unfold half
  conv_rhs => rw [←im,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f':=fun x:ℝ↦-(x^2)⁻¹) (fun x h↦(hasDerivAt_inv (ne_of_gt (mem_Ioi.mp h))).hasDerivWithinAt) inv_injective.injOn]
  apply setLIntegral_congr_fun measurableSet_Ioi;intro v hv
  change 0<v at hv
  rw [im]
  change (∫⁻u in Ioi (0:ℝ),ENNReal.ofReal ((v^3)⁻¹)*H v⁻¹ (u/v))=ENNReal.ofReal (|-(v^2)⁻¹|)*∫⁻u in Ioi (0:ℝ),H v⁻¹ u
  have imv:(fun a:ℝ↦v*a) '' Ioi 0=Ioi 0 := by
    ext x;constructor
    · rintro ⟨a,ha,rfl⟩;exact mul_pos hv (mem_Ioi.mp ha)
    · intro hx;exact ⟨x/v,div_pos (mem_Ioi.mp hx) hv,by field_simp⟩
  conv_lhs => rw [←imv,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f':=fun _↦v)
    (fun x _↦by simpa using ((hasDerivAt_id' x).const_mul v).hasDerivWithinAt) (mul_right_injective₀ hv.ne').injOn]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi;intro u hu
  change ENNReal.ofReal |v| *(ENNReal.ofReal ((v^3)⁻¹)*H v⁻¹ (v*u/v))=_
  rw [abs_of_pos hv,←mul_assoc,←ENNReal.ofReal_mul hv.le,mul_div_cancel_left₀ _ hv.ne',abs_neg,abs_of_nonneg (by positivity:0≤(v^2)⁻¹)]
  congr 2;field_simp

theorem inv_ok {F:Graph}(M:MGraph F)(I:good F) : good (iv F) := by
  have m:Measurable (pair F) := meas_pair M
  have m':Measurable (pair (iv F)) := meas_pair (meas_iv M)
  refine ⟨m'.aestronglyMeasurable,?_⟩
  have T : (∫⁻x,‖pair (iv F) x‖ₑ ∂half.prod half)=(∫⁻x,‖pair F x‖ₑ ∂half.prod half) := by
    rw [lintegral_prod _ m'.eNorm.aemeasurable,lintegral_prod _ m.eNorm.aemeasurable]
    rw [←positive_jac (fun v u↦‖pair F (v,u)‖ₑ)]
    apply setLIntegral_congr_fun measurableSet_Ioi;intro v hv
    apply setLIntegral_congr_fun measurableSet_Ioi;intro u hu
    have V : 0<v := mem_Ioi.mp hv
    change ‖pair (iv F) (v,u)‖ₑ=_
    rw [inv_density (mem_Ioi.mp hv) u,Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (by positivity:0≤(v^3)⁻¹),ENNReal.ofReal_mul (by positivity),←Real.eNorm_eq_ofReal_abs]
  rw [hasFiniteIntegral_iff_eNorm]
  exact T.trans_lt I.hasFiniteIntegral

#print axioms inv_ok
end AdS5CFT4.SUSY.IntegratedFrame
