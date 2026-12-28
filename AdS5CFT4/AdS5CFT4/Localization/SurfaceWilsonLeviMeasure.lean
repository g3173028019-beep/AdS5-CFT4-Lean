import AdS5CFT4.Localization.SphereYMHeatWilson

/-! The actual zero-flux mixed Wilson/surface Cartan integral for an
arbitrary finite Levi decomposition. Each block has its own Lebesgue
measure and Vandermonde; cross-block Vandermondes are deliberately
absent (the localization/zero-sector identification is physical input).
See Choi--Gomis--Izquierdo García, arXiv:2406.08541, (4.94)--(4.97).
Here the two real translated alternants are independent sources.
-/
noncomputable section
open MeasureTheory Polynomial Finset Matrix Real Complex
namespace AdS5CFT4.Localization.SurfaceWilson
open SphereYMHeat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev LeviCartan (n : ι → ℕ) := (l : ι) → cartan (n l)
def leviVolume (n : ι → ℕ) : Measure (LeviCartan n) :=
  Measure.pi (fun _ ↦ volume)

def blockWeight {n : ι → ℕ} (A : ℝ) (r s x : LeviCartan n) : ℂ :=
  ∏ l, (heatKernel A (r l) (s l) (x l):ℂ)

def blockIntegral {n : ι → ℕ} (A : ℝ) (r s : LeviCartan n) : ℂ :=
  ∫ x, blockWeight A r s x ∂leviVolume n

theorem block_integrable {n : ι → ℕ} {A : ℝ} (H : 0<A) (r s : LeviCartan n) :
    Integrable (blockWeight A r s) (leviVolume n) := by
  unfold blockWeight leviVolume
  exact Integrable.fintype_prod_dep (E:=fun l ↦ cartan (n l))
    (μ:=fun l ↦ (volume:Measure (cartan (n l))))
    (f:=fun l x ↦ (heatKernel A (r l) (s l) x:ℂ)) (fun l ↦ kernel_integrable H (r l) (s l))

theorem block_factorization {n : ι → ℕ} (A : ℝ) (r s : LeviCartan n) :
    blockIntegral A r s = ∏ l, (zeroIntegral A (r l) (s l):ℂ) := by
  unfold blockIntegral blockWeight leviVolume
  rw [integral_fintype_prod_eq_prod (μ:=fun l ↦ (volume:Measure (cartan (n l))))
    (fun l x ↦ (heatKernel A (r l) (s l) x:ℂ))]
  simp_rw [integral_complex_ofReal,zeroIntegral]

def blockVacuum (n : ι → ℕ) (A : ℝ) : ℂ :=
  blockIntegral A (0:LeviCartan n) 0

theorem vacuum_value (n : ι → ℕ) {A : ℝ} (H : 0<A) :
    blockVacuum n A =
      ∏ l, ((zeroPrefactor (n l) A * partition (n l)):ℂ) := by
  rw [blockVacuum,block_factorization]
  apply prod_congr rfl;intro l _
  rw [zero_rescale H]
  simp only [Pi.zero_apply,smul_zero,unit_eq_partition,ofReal_mul]

theorem vacuum_nonzero (n : ι → ℕ) {A : ℝ} (H : 0<A) :
    blockVacuum n A ≠ 0 := by
  rw [vacuum_value n H]
  exact prod_ne_zero_iff.mpr fun l _ ↦
    by exact_mod_cast (mul_pos (zeroPrefactor_pos (n l) H) (partition_pos (n l))).ne'

def markedSource {n : ι → ℕ} (l : ι) (j : Fin (n l)) (a : ℝ) : LeviCartan n :=
  Function.update (0:LeviCartan n) l (singleSource j a)

@[simp] theorem marked_here {n : ι → ℕ} (l : ι) (j : Fin (n l)) (a : ℝ) :
    markedSource l j a l = singleSource j a := by simp [markedSource]

theorem marked_other {n : ι → ℕ} {l m : ι} (h : m≠l) (j : Fin (n l)) (a : ℝ) :
    markedSource l j a m = 0 := by simp [markedSource,Function.update_of_ne h]

theorem block_marked {n : ι → ℕ} {A : ℝ} (H : 0<A) (l : ι) (j : Fin (n l)) (a b : ℝ) :
    blockIntegral A (markedSource l j a) (markedSource l j b) / blockVacuum n A =
       (unitIntegral (singleSource j (heatScale A*a)) (singleSource j (heatScale A*b)):ℂ) /
         partition (n l) := by
  have P := vacuum_nonzero n H
  unfold blockVacuum at P
  have V : blockIntegral A (markedSource l j a) (markedSource l j b) =
      (zeroIntegral A (singleSource j a) (singleSource j b):ℂ) *
        ∏ m ∈ univ.erase l, (zeroIntegral A (0:cartan (n m)) 0:ℂ) := by
    rw [block_factorization,←mul_prod_erase univ _ (mem_univ l)]
    simp only [marked_here]
    congr 1
    apply prod_congr rfl;intro m hm
    rw [marked_other (ne_of_mem_erase hm),marked_other (ne_of_mem_erase hm)]
  rw [V,blockVacuum,block_factorization,←mul_prod_erase univ _ (mem_univ l)]
  simp only [Pi.zero_apply]
  have Z (k : ℕ) : zeroIntegral A (0:cartan k) 0 ≠ 0 := by
    rw [zero_rescale H,smul_zero,unit_eq_partition]
    exact (mul_pos (zeroPrefactor_pos k H) (partition_pos k)).ne'
  have Q : (∏ m ∈ univ.erase l, (zeroIntegral A (0:cartan (n m)) 0:ℂ))≠0 :=
    prod_ne_zero_iff.mpr fun m _ ↦ ofReal_ne_zero.mpr (Z (n m))
  rw [mul_div_mul_right _ _ Q,zero_rescale H,zero_rescale H,smul_zero,unit_eq_partition,
    source_scale,source_scale,ofReal_mul,ofReal_mul]
  exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr (zeroPrefactor_pos (n l) H).ne')

#print axioms block_integrable
#print axioms block_factorization
#print axioms block_marked
end AdS5CFT4.Localization.SurfaceWilson
