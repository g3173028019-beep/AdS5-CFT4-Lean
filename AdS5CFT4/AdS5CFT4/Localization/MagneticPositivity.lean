import AdS5CFT4.Localization.MagneticUnshifted
/-! # Nondegenerate convergence of the magnetic sectors
The signed/complex intermediate oscillator integrals never turn a
physical mass into Lean's convention of a zero nonintegrable integral:
the measured sector is strictly positive and its original source is L¹. -/
open Real Finset MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.Localization.MagneticPositivity
open MagneticUnshifted MagneticMehta

theorem electric_positive {N : ℕ} (h : cartan N) : 0<sourceIntegral h := by
  have B (x : cartan N) : 0≤sourceWeight h x := mul_nonneg (sq_nonneg _) (prod_nonneg (fun _ _ ↦(exp_pos _).le))
  by_contra! H
  have Z : (∫x,sourceWeight h x ∂gaussianCartan N)=0 := le_antisymm H (integral_nonneg B)
  have V := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall B) (integrable_sourceWeight h)).mp Z
  have R : partition N=0 := by
    unfold partition sourceIntegral
    calc
      _ = ∫_x : cartan N,(0:ℝ) ∂gaussianCartan N := by
        apply integral_congr_ae;filter_upwards [V] with x h0
        have pos : 0<(∏i,exp (h i*x i)) := prod_pos (fun _ _ ↦exp_pos _)
        have g : weylWeight x=0 := (mul_eq_zero.mp h0).resolve_right pos.ne'
        simp [sourceWeight,g]
      _ = _ := by simp
  exact (partition_pos N).ne' R

theorem actual_integrable {N : ℕ} (B : cartan N) (z : ℂ) :
    0<raw B z ∧ Integrable (rho B z) (gaussianCartan N) := by
  have P : 0<raw B z := by rw [complete,measured];apply electric_positive
  exact ⟨P,Integrable.of_integral_ne_zero P.ne'⟩

#print axioms actual_integrable
end AdS5CFT4.Localization.MagneticPositivity
