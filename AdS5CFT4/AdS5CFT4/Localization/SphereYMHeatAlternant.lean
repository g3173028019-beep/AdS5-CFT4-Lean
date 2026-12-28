import AdS5CFT4.Localization.SphereYMHeatProduct
import AdS5CFT4.Localization.Eigenvalue

/-! Actual compact U(N) two-alternant heat kernel and its entire Poisson
series. The use as character/Pieri weights is a specified physical input
(Bassetto–Griguolo hep-th/9806037v3, Eqs. (3),(4),(6)).
-/
noncomputable section
open MeasureTheory Polynomial Finset Matrix Real Complex Filter
open scoped SchwartzMap FourierTransform
namespace AdS5CFT4.Localization.SphereYMHeat

abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

def heatKernel {N : ℕ} (A : ℝ) (r s x : cartan N) : ℝ :=
  (Matrix.vandermonde (fun i ↦ x i+r i)).det *
  (Matrix.vandermonde (fun i ↦ x i+s i)).det *
  ∏ i, Real.exp (-A*(x i)^2)

def rowPoly {N : ℕ} (r s : cartan N) (p q : Perm N) (i : Fin N) : ℝ[X] :=
  (X+C (r i))^(p i).val * (X+C (s i))^(q i).val

def signPair {N : ℕ} (p q : Perm N) : ℂ := ((eps p * eps q : ℝ):ℂ)

theorem det_rows {N : ℕ} (x : cartan N) :
    (Matrix.vandermonde x).det = ∑ p : Perm N, eps p * ∏ i, x i ^ (p i).val := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem kernel_expand {N : ℕ} {A : ℝ} (hA : 0<A) (r s x : cartan N) :
    (heatKernel A r s x:ℂ) =
      ∑ p : Perm N, ∑ q : Perm N, signPair p q *
        ∏ i, complexSchwartz hA (rowPoly r s p q i) (x i) := by
  unfold heatKernel
  rw [det_rows, det_rows]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  push_cast
  apply sum_congr rfl; intro p _
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro q _
  simp only [signPair,complex_apply,polyHeat,rowPoly,eval_mul,eval_pow,eval_add,eval_X,eval_C,
    ofReal_mul,ofReal_add,ofReal_pow,ofReal_exp,ofReal_neg,eps,ofReal_intCast,Finset.prod_mul_distrib]
  ring

def heatLattice {N : ℕ} (A : ℝ) (r s u : cartan N) : ℂ :=
  ∑' m : Lattice N, (heatKernel A r s (fun i ↦ u i+m i):ℂ)

def dualCell {N : ℕ} {A : ℝ} (hA : 0<A) (r s u : cartan N) (k : Lattice N) : ℂ :=
  ∑ p : Perm N, ∑ q : Perm N, signPair p q *
    ∏ i, 𝓕 (complexSchwartz hA (rowPoly r s p q i)) (k i) *
      AddCircle.fourier (k i) (u i:UnitAddCircle)

theorem source_prod_summable {N : ℕ} {A : ℝ} (hA : 0<A) (r s u : cartan N)
    (p q : Perm N) :
    Summable (fun m : Lattice N ↦ ‖signPair p q *
        ∏ i, complexSchwartz hA (rowPoly r s p q i) (u i+m i)‖) := by
  simp only [norm_mul]
  exact (pi_summable _ (fun i ↦ schwartz_summable (complexSchwartz hA (rowPoly r s p q i)) (u i))).mul_left _

theorem dual_prod_summable {N : ℕ} {A : ℝ} (hA : 0<A) (r s u : cartan N)
    (p q : Perm N) :
    Summable (fun k : Lattice N ↦ ‖signPair p q *
        ∏ i, 𝓕 (complexSchwartz hA (rowPoly r s p q i)) (k i) *
          AddCircle.fourier (k i) (u i:UnitAddCircle)‖) := by
  rw [show (fun k : Lattice N ↦ ‖signPair p q * ∏ i, 𝓕 (complexSchwartz hA (rowPoly r s p q i)) (k i) *
          AddCircle.fourier (k i) (u i:UnitAddCircle)‖)=
          (fun k : Lattice N ↦ ‖signPair p q‖ * ‖∏ i, 𝓕 (complexSchwartz hA (rowPoly r s p q i)) (k i) *
          AddCircle.fourier (k i) (u i:UnitAddCircle)‖) from funext (fun k ↦ norm_mul _ _)]
  exact (pi_summable _ (fun i ↦ dual_summable (complexSchwartz hA (rowPoly r s p q i)) (u i))).mul_left _

theorem norm_double_sum {N : ℕ} {f : Perm N → Perm N → Lattice N → ℂ}
    (H : ∀ p q, Summable (fun m ↦ ‖f p q m‖)) :
    Summable (fun m ↦ ‖∑ p, ∑ q, f p q m‖) := by
  have B : Summable (fun m ↦ ∑ p, ∑ q, ‖f p q m‖) :=
    summable_sum (fun p _ ↦ summable_sum (fun q _ ↦ H p q))
  apply B.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro m
  exact (norm_sum_le _ _).trans (sum_le_sum (fun p _ ↦ norm_sum_le _ _))

theorem heat_absolute {N : ℕ} {A : ℝ} (hA : 0<A) (r s u : cartan N) :
    Summable (fun m : Lattice N ↦ ‖(heatKernel A r s (fun i ↦ u i+m i):ℂ)‖) := by
  simp_rw [kernel_expand hA]
  exact norm_double_sum (source_prod_summable hA r s u)

theorem dual_absolute {N : ℕ} {A : ℝ} (hA : 0<A) (r s u : cartan N) :
    Summable (fun k : Lattice N ↦ ‖dualCell hA r s u k‖) :=
  norm_double_sum (dual_prod_summable hA r s u)

theorem heat_Poisson {N : ℕ} {A : ℝ} (hA : 0<A) (r s u : cartan N) :
    heatLattice A r s u = ∑' k : Lattice N, dualCell hA r s u k := by
  unfold heatLattice dualCell
  simp_rw [kernel_expand hA]
  rw [Summable.tsum_finsetSum (fun p _ ↦ summable_sum (fun q _ ↦ (source_prod_summable hA r s u p q).of_norm)),
      Summable.tsum_finsetSum (fun p _ ↦ summable_sum (fun q _ ↦ (dual_prod_summable hA r s u p q).of_norm))]
  apply sum_congr rfl; intro p _
  rw [Summable.tsum_finsetSum (fun q _ ↦ (source_prod_summable hA r s u p q).of_norm),
      Summable.tsum_finsetSum (fun q _ ↦ (dual_prod_summable hA r s u p q).of_norm)]
  apply sum_congr rfl; intro q _
  rw [tsum_mul_left,tsum_mul_left,product_Poisson]

#print axioms heat_absolute
#print axioms dual_absolute
#print axioms heat_Poisson
end AdS5CFT4.Localization.SphereYMHeat
