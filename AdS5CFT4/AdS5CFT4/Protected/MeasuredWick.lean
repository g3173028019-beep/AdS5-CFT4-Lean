import AdS5CFT4.Protected.UnitaryTraceSector
import AdS4CFT3.M2ActualProtectedDiagonalBlockProduct

/-! # All-degree complex Wick theorem on the actual matrix traces
The stabilizer of a list of ordered color pairs is the product of permutations of the
individual repeated-edge fibers. Its cardinal is exactly the factorial from the Gaussian
integral, including repeated colors. Thus the measured inner product equals the sum of
all color-index matchings, and the measured extremal three-point function sews a genuine
block product, not a planar or distinct-index approximation. -/
noncomputable section
namespace AdS5CFT4.Protected.MeasuredWick

open MeasureTheory Finset MvPolynomial
open scoped Classical ComplexConjugate
open AdS4CFT3.M2AllRankTraceGram (TraceType EdgeWord Coloring edgeWord symCount traceFeature
  sewnPair blockTrace)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (EdgeColor MatrixPoly wordExponent exponent_apply
  symCount_inventory literalTrace)
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (bag)
variable {N n m : ℕ}

private def fibers {α β : Type*} (v : α → β) :
    {π : Equiv.Perm α // v ∘ π = v} ≃ (∀ e, Equiv.Perm {i : α // v i = e}) where
  toFun p e := p.1.subtypeEquiv (fun i => by
    change v i = e ↔ v (p.1 i) = e
    rw [show v (p.1 i) = v i from congrFun p.2 i])
  invFun f := ⟨Equiv.ofFiberEquiv f, funext (Equiv.ofFiberEquiv_map f)⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    rfl
  right_inv f := by
    funext e
    ext ⟨i,hi⟩
    subst e
    rfl

theorem fiber_factorial (v : EdgeWord N n) :
    symCount v v = (Gaussian.multiplicity (wordExponent v):ℝ) := by
  have h (e : EdgeColor N) : Fintype.card {i : Fin n // v i = e} = wordExponent v e := by
    simp [Fintype.card_subtype, exponent_apply, bag, List.count_ofFn]
  calc
    symCount v v = (Fintype.card {p : TraceType n // v ∘ p = v}:ℝ) := by
      simp [symCount, Fintype.card_subtype]
    _ = (Fintype.card (∀ e, Equiv.Perm {i : Fin n // v i = e}):ℝ) := by
      rw [Fintype.card_congr (fibers v)]
    _ = _ := by simp [Fintype.card_pi, Fintype.card_perm, h, Gaussian.multiplicity]

private theorem eval_word (v : EdgeWord N n) (X : EdgeColor N → ℂ) :
    eval X (MvPolynomial.monomial (wordExponent v) (1:ℂ)) = Gaussian.wave (wordExponent v) X := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem word_expectation (u v : EdgeWord N n) :
    (∫ X, conj (Gaussian.wave (wordExponent u) X) * Gaussian.wave (wordExponent v) X
      ∂Gaussian.ensemble (EdgeColor N)) = (symCount v u:ℂ) := by
  rw [Gaussian.wave_moment, symCount_inventory]
  by_cases h : wordExponent u = wordExponent v
  · simp [h, fiber_factorial]
  · simp [h, Ne.symm h]

theorem measured_trace_pair (s t : TraceType n) :
    Gaussian.inner (literalTrace (N:=N) s) (literalTrace (N:=N) t) =
      (sewnPair (N:=N) (fun _ => 1) s t : ℂ) := by
  have ev (v : TraceType n) (X : EdgeColor N → ℂ) :
      eval X (literalTrace v) = ∑ i : Coloring N n, Gaussian.wave (wordExponent (edgeWord v i)) X := by
    simp [literalTrace, map_sum, eval_word]
  simp_rw [Gaussian.inner, ev, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      Gaussian.integrable_wave (wordExponent (edgeWord s i)) (wordExponent (edgeWord t j))))]
  simp_rw [integral_finsetSum _ (fun j _ => Gaussian.integrable_wave _ (wordExponent (edgeWord t j))),
    word_expectation, sewnPair, traceFeature, one_mul, Complex.ofReal_sum]

/-- All finite-N extremal color three-point functions in the trace-permutation basis:
the two incoming operators' color slots form a block sum, then every Gaussian sewing to
the outgoing conjugate is evaluated. There is no SU(N) or interacting claim here. -/
theorem extremal_three (s : TraceType n) (t : TraceType m) (r : TraceType (n+m)) :
    Gaussian.inner (literalTrace (N:=N) r) ((literalTrace s) * (literalTrace t)) =
      (sewnPair (N:=N) (fun _ => 1) r (blockTrace s t):ℂ) := by
  rw [← AdS4CFT3.M2ActualProtectedDiagonalBlockProduct.literal_block_product,
      measured_trace_pair]

end AdS5CFT4.Protected.MeasuredWick
#print axioms AdS5CFT4.Protected.MeasuredWick.fiber_factorial
#print axioms AdS5CFT4.Protected.MeasuredWick.measured_trace_pair
#print axioms AdS5CFT4.Protected.MeasuredWick.extremal_three
