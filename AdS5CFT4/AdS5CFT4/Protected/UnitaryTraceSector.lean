import AdS5CFT4.Protected.AdjointGaussian
import AdS4CFT3.M2ActualProtectedDiagonalSymmetricImage
import AdS4CFT3.M2ActualProtectedSchurRank
import AdS4CFT3.D4FluxActualSingleFlavorHilbertSeries

/-! # The actual free U(N) holomorphic trace sector at every degree
We transport common *algebraic* facts (similarity-invariant trace polynomials,
the symmetric diagonal image, bialternant basis and partition count); we do not use the
ABJM expectation, edge weight, R charge, flux, or measured quotient. Our Gram is an
independent N²-entry probability integral. The Gaussian radical and Hilbert series follow
for that specific integral. At coincident points spacetime propagators are stripped off.
-/
noncomputable section
namespace AdS5CFT4.Protected.TraceSector

open AdS4CFT3
open M2AllRankTraceGram (TraceType)
open M2ActualProtectedTracePolynomialFeatures (literalOperator literalTrace MatrixPoly EdgeColor)
open M2ActualProtectedTracePolynomialEvaluation (Mat contract readMatrix actual_operator_eval)
open M2ActualProtectedDiagonalTraceSpace (diagMap diagMap_zero_iff_literal symmetricLayer)
open M2ActualProtectedDiagonalSymmetricImage (actual_full_symmetric_diagonal_range)
open D4FluxActualSingleFlavorFixedSector (Labels fixedBasis)
open M2ActualProtectedSchurRank (symmetricFlavorEquiv)
open scoped Classical ComplexConjugate

abbrev Coefficients (n : ℕ) := TraceType n → ℂ

def literalMap (N n : ℕ) : Coefficients n →ₗ[ℂ] MatrixPoly N where
  toFun := literalOperator
  map_add' a b := by simp [literalOperator, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [literalOperator, Finset.smul_sum, mul_smul]

/-- Exact integral of the U(N) closed color words; complex conjugation on the first slot.
Entries are unconstrained complex variables, *not* independent eigenvalues. -/
def pairing (N : ℕ) {n m : ℕ} (a : Coefficients n) (b : Coefficients m) : ℂ :=
  Gaussian.inner (literalMap N n a) (literalMap N m b)

theorem actual_trace_integral (N : ℕ) {n m : ℕ} (a : Coefficients n) (b : Coefficients m) :
    pairing N a b =
    ∫ X : EdgeColor N → ℂ, conj (∑ s, a s * contract s (Matrix.of (fun i j => X (i,j)))) *
       (∑ t, b t * contract t (Matrix.of (fun i j => X (i,j)))) ∂Gaussian.ensemble (EdgeColor N) := by
  unfold pairing Gaussian.inner
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro X
  let Z : Mat N := Matrix.of (fun i j => X (i,j))
  change conj (MvPolynomial.eval (readMatrix Z) (literalOperator a)) *
        (MvPolynomial.eval (readMatrix Z) (literalOperator b)) = _
  rw [actual_operator_eval, actual_operator_eval]

theorem exact_radical (N : ℕ) {n : ℕ} (a : Coefficients n) :
    pairing N a a = 0 ↔ literalOperator (N:=N) a = 0 :=
  Gaussian.inner_self_zero_iff _

theorem exact_radical_diagonal (N : ℕ) {n : ℕ} (a : Coefficients n) :
    pairing N a a = 0 ↔ diagMap N n a = 0 :=
  (exact_radical N a).trans (diagMap_zero_iff_literal a).symm

theorem kernel_eq (N n : ℕ) :
    LinearMap.ker (literalMap N n) = LinearMap.ker (diagMap N n) := by
  ext a
  exact (diagMap_zero_iff_literal a).symm

/-- The physically read free-trace sector modulo *exactly* the null operators of the
N²-dimensional complex Gaussian probability measure, not the null vectors of a free
formal permutation algebra. -/
abbrev Sector (N n : ℕ) := Coefficients n ⧸ LinearMap.ker (literalMap N n)

def restrictEquiv (N n : ℕ) : Sector N n ≃ₗ[ℂ] symmetricLayer N n :=
  (Submodule.quotEquivOfEq _ _ (kernel_eq N n)).trans
    ((diagMap N n).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (actual_full_symmetric_diagonal_range N n)))

theorem restrict_mk (N n : ℕ) (a : Coefficients n) :
    ((restrictEquiv N n (Submodule.Quotient.mk a)) : MvPolynomial (Fin N) ℂ) = diagMap N n a := by
  unfold restrictEquiv
  simp only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivRange_apply_mk (diagMap N n) a

/-- Young-diagram Schur basis on the original finite-color measured quotient.
The common level-one coordinate embedding below is only an algebraic inverse to
renaming the eigenvalue variables; it transports no ABJM inner product. -/
def schurBasis (N n : ℕ) : Module.Basis (Labels N n) ℂ (Sector N n) :=
  (fixedBasis (N:=N) (k:=1) (J:=n) 0).map
    ((restrictEquiv N n).trans (symmetricFlavorEquiv N n 0)).symm

theorem rank (N n : ℕ) : Module.finrank ℂ (Sector N n) = Fintype.card (Labels N n) :=
  Module.finrank_eq_card_basis (schurBasis N n)

private theorem rank_count (N n : ℕ) :
    Module.finrank ℂ (Sector N n) = D4FluxActualSingleFlavorHilbertSeries.count N 1 n 0 :=
  ((restrictEquiv N n).trans (symmetricFlavorEquiv N n 0)).finrank_eq

theorem hilbert_summable (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (h1 : t < 1) :
    Summable (fun n : ℕ => (Module.finrank ℂ (Sector N n):ℝ)*t^n) := by
  simpa only [rank_count, one_mul] using
    D4FluxActualSingleFlavorHilbertSeries.actual_series_summable (k:=1) t ht h1 N 0

theorem hilbert_series (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (h1 : t < 1) :
    (∑' n : ℕ, (Module.finrank ℂ (Sector N n):ℝ)*t^n) =
      ∏ j ∈ Finset.range N, (1-t^(j+1))⁻¹ := by
  simpa only [rank_count, one_mul] using
    D4FluxActualSingleFlavorHilbertSeries.actual_hilbert_series (k:=1) t ht h1 N 0

end AdS5CFT4.Protected.TraceSector
#print axioms AdS5CFT4.Protected.TraceSector.actual_trace_integral
#print axioms AdS5CFT4.Protected.TraceSector.exact_radical_diagonal
#print axioms AdS5CFT4.Protected.TraceSector.schurBasis
#print axioms AdS5CFT4.Protected.TraceSector.hilbert_series
