import AdS5CFT4.SUSY.RadialSpectralMoments
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Real Hermitian scalar-source radial correlator matrix.
Physical input: source-state overlaps with a common
orthonormal cylinder spectral decomposition are real (the
chosen scalar channel/convention), reference norms finite,
energies ordered and nonnegative. The actual matrix entry
series is the corresponding spectral bilinear read. We
derive the positive measured quadratic form and all sum
interchanges, not a fitted matrix at finitely many times. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialMatrix
open Real Finset Filter Set
open scoped Topology BigOperators

structure Spectrum (m:ℕ) where
  energy : ℕ→ℝ
  ordered : Monotone energy
  nonnegative : ∀n,0≤energy n
  row : ℕ→(Fin m→ℝ)
  finiteReference : Summable (fun n=>∑i:Fin m,(row n i)^2)

def rowNorm {m:ℕ}(d:Spectrum m)(n:ℕ):ℝ:=∑i:Fin m,(d.row n i)^2
def vectorNorm {m:ℕ}(x:Fin m→ℝ):ℝ:=∑i:Fin m,(x i)^2
def overlap {m:ℕ}(d:Spectrum m)(n:ℕ)(x:Fin m→ℝ):ℝ:=∑i:Fin m,d.row n i*x i
def cell {m:ℕ}(d:Spectrum m)(t:ℝ)(i j:Fin m)(n:ℕ):ℝ:=
  d.row n i*d.row n j*exp (-t*d.energy n)
def matrix {m:ℕ}(d:Spectrum m)(t:ℝ)(i j:Fin m):ℝ:=∑'n,cell d t i j n

def positiveCell {m:ℕ}(d:Spectrum m)(t:ℝ)(x:Fin m→ℝ)(n:ℕ):ℝ:=
  (overlap d n x)^2*exp (-t*d.energy n)
def positiveRead {m:ℕ}(d:Spectrum m)(t:ℝ)(x:Fin m→ℝ):ℝ:=∑'n,positiveCell d t x n

def quadraticRead {m:ℕ}(d:Spectrum m)(t:ℝ)(x:Fin m→ℝ):ℝ:=
  ∑i:Fin m,∑j:Fin m,(x i*x j)*matrix d t i j

lemma rowNorm_nonneg {m:ℕ}(d:Spectrum m)(n:ℕ):0≤rowNorm d n:=by unfold rowNorm;positivity
lemma vectorNorm_nonneg {m:ℕ}(x:Fin m→ℝ):0≤vectorNorm x:=by unfold vectorNorm;positivity

lemma overlap_sq_bound {m:ℕ}(d:Spectrum m)(n:ℕ)(x:Fin m→ℝ):
    (overlap d n x)^2≤rowNorm d n*vectorNorm x:=
  sum_mul_sq_le_sq_mul_sq univ (d.row n) x

lemma actual_positive_summable {m:ℕ}(d:Spectrum m)(x:Fin m→ℝ){t:ℝ}(T:0≤t):
    Summable (positiveCell d t x):=by
  have F:Summable (rowNorm d):=d.finiteReference
  apply (F.mul_right (vectorNorm x)).of_nonneg_of_le
  · intro n;unfold positiveCell;positivity
  · intro n
    have E:exp (-t*d.energy n)≤1:=exp_le_one_iff.mpr (by nlinarith [d.nonnegative n])
    calc
      positiveCell d t x n≤(overlap d n x)^2:=mul_le_of_le_one_right (sq_nonneg _) E
      _≤rowNorm d n*vectorNorm x:=overlap_sq_bound _ _ _

lemma row_cross_bound {m:ℕ}(d:Spectrum m)(n:ℕ)(i j:Fin m):
    ‖d.row n i*d.row n j‖≤rowNorm d n:=by
  have A:(d.row n i)^2≤rowNorm d n:=single_le_sum (f:=fun k:Fin m=>(d.row n k)^2)
    (fun k _=>sq_nonneg _) (mem_univ i)
  have B:(d.row n j)^2≤rowNorm d n:=single_le_sum (f:=fun k:Fin m=>(d.row n k)^2)
    (fun k _=>sq_nonneg _) (mem_univ j)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  nlinarith [sq_nonneg (|d.row n i|-|d.row n j|),sq_abs (d.row n i),sq_abs (d.row n j)]

lemma actual_cell_summable {m:ℕ}(d:Spectrum m)(i j:Fin m){t:ℝ}(T:0≤t):
    Summable (cell d t i j):=by
  have F:Summable (rowNorm d):=d.finiteReference
  apply F.of_norm_bounded
  intro n
  unfold cell
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  have E:exp (-t*d.energy n)≤1:=exp_le_one_iff.mpr (by nlinarith [d.nonnegative n])
  exact (mul_le_of_le_one_right (norm_nonneg _) E).trans (row_cross_bound d n i j)

lemma actual_cell_quadratic {m:ℕ}(d:Spectrum m)(x:Fin m→ℝ)(t:ℝ)(n:ℕ):
    (∑i:Fin m,∑j:Fin m,(x i*x j)*cell d t i j n)=positiveCell d t x n:=by
  unfold positiveCell overlap
  rw [pow_two,Finset.sum_mul,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  unfold cell
  ring

theorem actual_quadratic_matrix_read {m:ℕ}(d:Spectrum m)(x:Fin m→ℝ){t:ℝ}(T:0≤t):
    quadraticRead d t x=positiveRead d t x:=by
  unfold quadraticRead matrix positiveRead
  simp_rw [←tsum_mul_left]
  calc
    _=∑'n,∑i:Fin m,∑j:Fin m,(x i*x j)*cell d t i j n:=by
      rw [Summable.tsum_finsetSum (fun i _=>summable_sum (fun j _=>
        (actual_cell_summable d i j T).mul_left _))]
      apply sum_congr rfl
      intro i _
      rw [Summable.tsum_finsetSum (fun j _=>(actual_cell_summable d i j T).mul_left _)]
    _=_:=tsum_congr (actual_cell_quadratic d x t)

def separates {m:ℕ}(d:Spectrum m):Prop:=∀x:Fin m→ℝ,x≠0→∃n,overlap d n x≠0

theorem actual_positive_matrix {m:ℕ}(d:Spectrum m)(S:separates d)(x:Fin m→ℝ)(X:x≠0)
    {t:ℝ}(T:0≤t):0<quadraticRead d t x:=by
  rw [actual_quadratic_matrix_read d x T]
  obtain ⟨n,H⟩:=S x X
  have P:0<positiveCell d t x n:=mul_pos (sq_pos_of_ne_zero H) (exp_pos _)
  exact P.trans_le ((actual_positive_summable d x T).le_tsum n
    (fun k _=>by unfold positiveCell;positivity))

#print axioms actual_positive_summable
#print axioms actual_quadratic_matrix_read
#print axioms actual_positive_matrix
end AdS5CFT4.SUSY.RadialMatrix
