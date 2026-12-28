import AdS5CFT4.Localization.MatrixIntegral

/-! # Exact Gaussian center separation at the level of Cartan-source integrals

Translation of the Vandermonde, completion of a real Gaussian square, and
factorization on the product measure are all applied before any large-N limit.
The traceless observable is measured on the actual centered eigenvalue vector;
it is not defined by dividing the U(N) answer by an external factor. -/
open Polynomial MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal
noncomputable section
namespace AdS5CFT4.Localization

private theorem pdf_tilt (x t : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (t*x) = Real.exp (t^2/2) * gaussianPDFReal t 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem shifted_moment (d : ℕ) (t : ℝ) :
    tiltedMoment d t = Real.exp (t^2/2) * ∫ x : ℝ, (x+t)^d ∂stdGaussian := by
  have hm : stdGaussian.map (fun x : ℝ ↦ x+t) = gaussianReal t 1 := by
    simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) t)
  have hmom : (∫ x : ℝ, x^d ∂gaussianReal t 1) = ∫ x : ℝ, (x+t)^d ∂stdGaussian := by
    rw [← hm]
    exact integral_map (by fun_prop) (by fun_prop)
  rw [← hmom, tiltedMoment, integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul]
  linear_combination x^d * pdf_tilt x t

private def transTerm {N} (p q : Equiv.Perm (Fin N)) (h x : cartan N) : ℝ :=
  eps p * eps q * ∏ i, (x i+h i)^((p i).val + (q i).val)

private theorem transIntegrable {N} (p q : Equiv.Perm (Fin N)) (h : cartan N) :
    Integrable (transTerm p q h) (gaussianCartan N) := by
  apply Integrable.const_mul
  apply Integrable.fintype_prod (f := fun i : Fin N ↦ fun z : ℝ ↦
    (z+h i)^((p i).val + (q i).val))
  intro i
  apply (integrable_gaussianPoly ((X+C (h i))^((p i).val+(q i).val)) 0).congr
  filter_upwards with z
  simp [eval_pow, eval_add]

def translatedWeyl {N} (h : cartan N) : ℝ :=
  ∫ x : cartan N, weylWeight (fun i ↦ x i + h i) ∂gaussianCartan N

private theorem translatedWeyl_formula {N} (h : cartan N) :
    translatedWeyl h = ∑ p : Equiv.Perm (Fin N), ∑ q : Equiv.Perm (Fin N),
      eps p * eps q * ∏ i, ∫ z : ℝ, (z+h i)^((p i).val+(q i).val) ∂stdGaussian := by
  have hx (x : cartan N) : weylWeight (fun i ↦ x i + h i) =
      ∑ p : Equiv.Perm (Fin N), ∑ q : Equiv.Perm (Fin N), transTerm p q h x := by
    simpa [sourceWeight, mixedTerm, transTerm] using sourceWeight_expansion (0 : cartan N)
      (fun i ↦ x i+h i)
  unfold translatedWeyl
  simp_rw [hx]
  rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ transIntegrable p q h))]
  apply sum_congr rfl; intro p _
  rw [integral_finsetSum _ (fun q _ ↦ transIntegrable p q h)]
  apply sum_congr rfl; intro q _
  unfold transTerm
  rw [integral_const_mul]
  congr 1
  exact integral_fin_nat_prod_eq_prod (μ := fun _ : Fin N ↦ stdGaussian)
    (fun i : Fin N ↦ fun z : ℝ ↦ (z+h i)^((p i).val+(q i).val))

/-- Cameron–Martin shift for the full interacting eigenvalue density Δ²dγ^N. -/
theorem sourceIntegral_completed_square {N} (h : cartan N) :
    sourceIntegral h = Real.exp (∑ i, (h i)^2/2) * translatedWeyl h := by
  rw [sourceIntegral_permutation_formula, translatedWeyl_formula, Real.exp_sum, Finset.mul_sum]
  apply sum_congr rfl; intro p _
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro q _
  simp_rw [shifted_moment, Finset.prod_mul_distrib]
  ring

theorem translatedWeyl_common {N} (h : cartan N) (a : ℝ) :
    translatedWeyl (fun i ↦ h i + a) = translatedWeyl h := by
  unfold translatedWeyl
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [← add_assoc]
  exact weylWeight_shift _ _

/-- Exact decoupled center response at every anisotropic source and finite N. -/
theorem sourceIntegral_common_shift {N} (h : cartan N) (a : ℝ) :
    sourceIntegral (fun i ↦ h i+a) =
      Real.exp (a*(∑ i, h i) + N*a^2/2) * sourceIntegral h := by
  rw [sourceIntegral_completed_square, sourceIntegral_completed_square, translatedWeyl_common,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  have he (i : Fin N) : (h i+a)^2/2 = a*h i + a^2/2 + (h i)^2/2 := by ring
  simp only [he, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Actual projected traceless degree of freedom for a labelled Hermitian spectrum. -/
def traceFree {N} (x : cartan N) : cartan N := fun i ↦ x i - (∑ k, x k)/N

theorem traceFree_sum {N} (hN : 0 < N) (x : cartan N) : ∑ i, traceFree x i = 0 := by
  simp only [traceFree, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp; ring

/-- The SU(N) Wilson insertion is computed on the projected eigenvalues. -/
def wilsonSU (N : ℕ) (t : ℝ) : ℝ :=
  (∑ j : Fin N, ∫ x : cartan N, weylWeight x * Real.exp (t * traceFree x j)
    ∂gaussianCartan N) / (N * partition N)

private theorem centeredExponential {N} (j : Fin N) (t : ℝ) (x : cartan N) :
    sourceWeight (fun i ↦ singleSource j t i - t/N) x =
      weylWeight x * Real.exp (t * traceFree x j) := by
  unfold sourceWeight
  rw [← Real.exp_sum]
  congr 2
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hsingle : (∑ i, singleSource j t i * x i) = t*x j := by
    rw [sum_eq_single j]
    · simp [singleSource]
    · intro k _ hk; simp [singleSource, hk]
    · simp
  rw [hsingle, ← Finset.mul_sum, traceFree]
  ring

theorem wilsonSU_factor (N : ℕ) (hN : 0 < N) (t : ℝ) :
    wilsonSU N t = Real.exp (-t^2/(2*N)) * wilson N t := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs (j : Fin N) :
      (∫ x : cartan N, weylWeight x * Real.exp (t * traceFree x j) ∂gaussianCartan N) =
        Real.exp (-t^2/(2*N)) * sourceIntegral (singleSource j t) := by
    simp_rw [← centeredExponential]
    change sourceIntegral (fun i ↦ singleSource j t i - t/N) = _
    have H := sourceIntegral_common_shift (singleSource j t) (-(t/N))
    simp_rw [sub_eq_add_neg]
    rw [H]
    congr 2
    have hsingle : ∑ i, singleSource j t i = t := by simp [singleSource]
    rw [hsingle]
    field_simp
    <;> ring
  simp only [wilsonSU, wilson, hs, ← Finset.mul_sum]
  ring

#print axioms sourceIntegral_common_shift
#print axioms wilsonSU_factor

end AdS5CFT4.Localization
