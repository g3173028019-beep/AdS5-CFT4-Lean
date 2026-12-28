import AdS5CFT4.Localization.SphereYMHeatAlternant

/-! The literal zero Fourier vector, including arbitrary shifted alternants,
is an independently integrable Euclidean Cartan density. -/
noncomputable section
open MeasureTheory Polynomial Finset Matrix Real Complex
open scoped FourierTransform SchwartzMap
namespace AdS5CFT4.Localization.SphereYMHeat

def zeroIntegral {N : ℕ} (A : ℝ) (r s : cartan N) : ℝ :=
  ∫ x : cartan N, heatKernel A r s x

theorem fourier_zero_actual {A : ℝ} (hA : 0<A) (p : ℝ[X]) :
    𝓕 (complexSchwartz hA p) 0 = ∫ x : ℝ, (polyHeat A p x:ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp [complex_apply]

theorem kernel_integrable {N : ℕ} {A : ℝ} (hA : 0<A) (r s : cartan N) :
    Integrable (fun x : cartan N ↦ (heatKernel A r s x:ℂ)) := by
  simp_rw [kernel_expand hA]
  apply integrable_finsetSum; intro p _
  apply integrable_finsetSum; intro q _
  apply Integrable.const_mul
  apply Integrable.fintype_prod
  intro i
  exact (complexSchwartz hA (rowPoly r s p q i)).integrable (μ:=volume)

theorem zero_cell_actual {N : ℕ} {A : ℝ} (hA : 0<A) (r s u : cartan N) :
    dualCell hA r s u 0 = (zeroIntegral A r s:ℂ) := by
  rw [zeroIntegral]
  have H : (∫ x : cartan N, (heatKernel A r s x:ℂ)) = (((∫ x : cartan N, heatKernel A r s x):ℝ):ℂ) := integral_ofReal
  rw [← H]
  simp_rw [kernel_expand hA]
  unfold dualCell
  simp only [Pi.zero_apply,Int.cast_zero,AddCircle.fourier_zero,mul_one,fourier_zero_actual]
  rw [volume_pi,integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦
    (Integrable.fintype_prod (fun i : Fin N ↦
      (complexSchwartz hA (rowPoly r s p q i)).integrable (μ:=volume))).const_mul _))]
  apply sum_congr rfl; intro p _
  rw [integral_finsetSum _ (fun q _ ↦ (Integrable.fintype_prod (fun i : Fin N ↦
      (complexSchwartz hA (rowPoly r s p q i)).integrable (μ:=volume))).const_mul _)]
  apply sum_congr rfl; intro q _
  rw [integral_const_mul]
  congr 1
  simpa only [complex_apply] using
    (integral_fin_nat_prod_eq_prod (fun i : Fin N ↦ fun x : ℝ ↦ complexSchwartz hA (rowPoly r s p q i) x)).symm

#print axioms kernel_integrable
#print axioms zero_cell_actual
end AdS5CFT4.Localization.SphereYMHeat
