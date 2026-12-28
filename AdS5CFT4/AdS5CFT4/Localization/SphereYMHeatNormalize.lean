import AdS5CFT4.Localization.SphereYMHeatUnit

/-! Actual Lebesgue-to-probability normalization and common dilation
of the Poisson zero vector. Both translated Vandermondes retain the
same determinant degree. -/
noncomputable section
open MeasureTheory Polynomial Finset Matrix Real
open scoped SchwartzMap NNReal
namespace AdS5CFT4.Localization.SphereYMHeat
open CharacteristicHeat

abbrev unitTime : ℝ := 1/2
def volumeFactor : ℝ := sqrt (2*π)

theorem volumeFactor_pos : 0<volumeFactor := by unfold volumeFactor;positivity

theorem gaussian_volume_poly (p : ℝ[X]) :
    (∫ x : ℝ, polyHeat unitTime p x) = volumeFactor * gaussianPoly p 0 := by
  unfold gaussianPoly
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  simp only [zero_mul,exp_zero,mul_one]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ProbabilityTheory.gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,
    polyHeat,unitTime,volumeFactor]
  field_simp [show sqrt (2*π)≠0 by positivity]

def pairPoly {N : ℕ} (r s : cartan N) (p q : Perm N) (i : Fin N) : ℝ[X] :=
  shiftedHermite (p i) (r i)*shiftedHermite (q i) (s i)

theorem heat_unit_expand {N : ℕ} (r s x : cartan N) :
    heatKernel unitTime r s x = ∑ p : Perm N, ∑ q : Perm N,
      eps p*eps q*∏ i,polyHeat unitTime (pairPoly r s p q i) (x i) := by
  change unitWeight r s x * _ = _
  rw [unit_expand]
  simp_rw [Finset.sum_mul]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  simp only [polyHeat,pairPoly,shiftedHermite,eval_mul,eval_comp,eval_add,eval_X,eval_C,
    Finset.prod_mul_distrib]
  ring

theorem pairVolume_i {N : ℕ} (r s : cartan N) (p q : Perm N) :
    Integrable (fun x : cartan N ↦ eps p*eps q*∏ i,polyHeat unitTime (pairPoly r s p q i) (x i))
      (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) := by
  apply Integrable.const_mul
  apply Integrable.fintype_prod (f := fun i : Fin N ↦ polyHeat unitTime (pairPoly r s p q i))
  intro i
  exact (realSchwartz (show 0<unitTime by norm_num) (pairPoly r s p q i)).integrable

theorem volume_unit {N : ℕ} (r s : cartan N) :
    zeroIntegral unitTime r s = volumeFactor^N * unitIntegral r s := by
  unfold zeroIntegral
  simp_rw [heat_unit_expand r s]
  rw [volume_pi,integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ pairVolume_i r s p q)),
      unit_gram,Finset.mul_sum]
  apply sum_congr rfl; intro p _
  rw [integral_finsetSum _ (fun q _ ↦ pairVolume_i r s p q),Finset.mul_sum]
  apply sum_congr rfl; intro q _
  rw [integral_const_mul,integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin N ↦ (volume:Measure ℝ))
        (fun i ↦ polyHeat unitTime (pairPoly r s p q i))]
  simp_rw [gaussian_volume_poly,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold shiftGram pairPoly
  ring

def degSum (N : ℕ) : ℕ := ∑ i : Fin N, i.val

theorem det_scale {N : ℕ} (c : ℝ) (x : cartan N) :
    (Matrix.vandermonde (fun i ↦ c*x i)).det = c^(degSum N)*(Matrix.vandermonde x).det := by
  rw [det_rows,det_rows,Finset.mul_sum]
  apply sum_congr rfl;intro p _
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have E : (∑ i, (p i).val)=degSum N := Equiv.sum_comp p (fun i : Fin N ↦ i.val)
  rw [E]
  ring

theorem dilation_point {N : ℕ} {A d : ℝ} (D : 0<d) (H : A*d⁻¹^2 = unitTime)
    (r s x : cartan N) :
    heatKernel A r s (d⁻¹ • x) =
      d⁻¹^(2*degSum N) * heatKernel unitTime (d • r) (d • s) x := by
  unfold heatKernel
  have R : (fun i ↦ (d⁻¹ • x) i+r i) = fun i ↦ d⁻¹*(x i+(d • r) i) := by
    funext i;simp only [Pi.smul_apply,smul_eq_mul]
    field_simp [D.ne'] <;> ring
  have S : (fun i ↦ (d⁻¹ • x) i+s i) = fun i ↦ d⁻¹*(x i+(d • s) i) := by
    funext i;simp only [Pi.smul_apply,smul_eq_mul]
    field_simp [D.ne'] <;> ring
  rw [R,S,det_scale,det_scale]
  have E (i : Fin N) : Real.exp (-A*((d⁻¹ • x) i)^2)=Real.exp (-unitTime*(x i)^2) := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
    congr 1
    linear_combination -(x i)^2*H
  simp_rw [E,show 2*degSum N=degSum N+degSum N by omega,pow_add]
  ring

def heatScale (A : ℝ) : ℝ := sqrt (2*A)
def zeroPrefactor (N : ℕ) (A : ℝ) : ℝ :=
  (heatScale A)⁻¹^(2*degSum N) * volumeFactor^N / (heatScale A)^N

theorem heatScale_pos {A : ℝ} (H : 0<A) : 0<heatScale A := by unfold heatScale; positivity

theorem heatScale_sq {A : ℝ} (H : 0<A) : (heatScale A)^2 = 2*A :=
  Real.sq_sqrt (by positivity)

theorem zeroPrefactor_pos (N : ℕ) {A : ℝ} (H : 0<A) : 0<zeroPrefactor N A := by
  unfold zeroPrefactor;have := heatScale_pos H;have := volumeFactor_pos;positivity

theorem zero_rescale {N : ℕ} {A : ℝ} (H : 0<A) (r s : cartan N) :
    zeroIntegral A r s =
      zeroPrefactor N A * unitIntegral (heatScale A • r) (heatScale A • s) := by
  let d := heatScale A
  have D : 0<d := heatScale_pos H
  have S : d^2=2*A := heatScale_sq H
  have T : A*d⁻¹^2=unitTime := by rw [inv_pow,S];unfold unitTime;field_simp <;> ring
  have V := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (cartan N)) (heatKernel A r s) D.le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at V
  simp_rw [dilation_point D T r s,integral_const_mul,smul_eq_mul] at V
  change d⁻¹^(2*degSum N) * zeroIntegral unitTime (d • r) (d • s) = d^N * zeroIntegral A r s at V
  rw [volume_unit] at V
  unfold zeroPrefactor
  change _=d⁻¹^(2*degSum N)*volumeFactor^N/d^N*_
  apply (mul_left_cancel₀ (show d^N≠0 by positivity))
  rw [←V]
  field_simp
  ring

#print axioms volume_unit
#print axioms dilation_point
#print axioms zero_rescale
end AdS5CFT4.Localization.SphereYMHeat
