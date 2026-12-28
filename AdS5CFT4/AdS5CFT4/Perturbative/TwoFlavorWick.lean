import AdS5CFT4.Protected.ColorLoops
import AdS4CFT3.M2AllRankProtectedCrossSewing

/-! # Full two-flavor free finite-color Wick kernel

X and Z are independent N×N complex Gaussian matrices: realize them concretely
as the two diagonal blocks of one 2N×2N matrix of independent unit complex
Gaussian entries. Off-diagonal entries are never used and integrate to one.
This transports the measured repeated-entry Wick theorem (not a list of
invented pairings). The right trace is complex conjugated in the inner product;
the reversed color arrows are encoded by matching the original ordered
(row,column) pairs. Trace wiring is arbitrary, so multiple traces are allowed.
The universal spacetime factor for separated insertions is stripped off. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwoFlavorWick
open AdS4CFT3.M2AllRankTraceGram
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (MatrixPoly EdgeColor wordExponent)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (word_product)
open AdS5CFT4.Protected (Gaussian.ensemble Gaussian.wave Gaussian.inner)
open AdS5CFT4.Protected
open MvPolynomial Finset MeasureTheory
open scoped Classical ComplexConjugate
variable {n N : ℕ}

def tag (f : Bool) (i : Fin N) : Fin (N+N) :=
  finSumFinEquiv (if f then Sum.inr i else Sum.inl i)

theorem tag_eq (f g : Bool) (i j : Fin N) :
    tag f i = tag g j ↔ f=g ∧ i=j := by
  unfold tag
  rw [finSumFinEquiv.injective.eq_iff]
  cases f <;> cases g <;> simp

def painted (f : Bool) (e : EdgeColor N) : EdgeColor (N+N) :=
  (tag f e.1, tag f e.2)

theorem painted_eq (f g : Bool) (e h : EdgeColor N) :
    painted f e = painted g h ↔ f=g ∧ e=h := by
  simp only [painted, Prod.ext_iff, tag_eq]
  tauto

def tagged (f : Fin n → Bool) (s : TraceType n) (u : Coloring N n) : EdgeWord (N+N) n :=
  fun i => painted (f i) (edgeWord s u i)

/-- Explicit contracted product of coordinate functions, one for each flavor
and index pair. The permutation cycles are the individual trace components. -/
def operator (f : Fin n → Bool) (s : TraceType n) : MatrixPoly (N+N) :=
  ∑ u : Coloring N n, ∏ i : Fin n, X (tagged f s u i)

theorem eval_operator (f : Fin n → Bool) (s : TraceType n)
    (M : EdgeColor (N+N) → ℂ) :
    eval M (operator f s) =
      ∑ u : Coloring N n, Gaussian.wave (wordExponent (tagged f s u)) M := by
  simp only [operator, word_product, map_sum, eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Gaussian.wave]

theorem match_iff (f g : Fin n → Bool) (s t p : TraceType n) (u v : Coloring N n) :
    tagged g t v ∘ p = tagged f s u ↔ g ∘ p = f ∧ edgeWord t v ∘ p = edgeWord s u := by
  simp only [funext_iff, Function.comp_apply, tagged, painted_eq, forall_and]

/-- One fixed sewing: color degeneracy is exactly N to the number of closed
double lines, provided every sewn pair has matching species, and zero otherwise. -/
theorem match_sum (f g : Fin n → Bool) (s t p : TraceType n) :
    (∑ u : Coloring N n, ∑ v : Coloring N n, if tagged g t v ∘ p = tagged f s u
      then (1:ℂ) else 0) = if g ∘ p = f then (N:ℂ)^(ColorLoops.cycles (ColorLoops.loopPerm s t p)) else 0 := by
  by_cases h : g ∘ p = f
  · simp only [match_iff,h,true_and,ite_true]
    exact_mod_cast ColorLoops.single_match_sum N s t p
  · simp [match_iff,h]

/-- Exact arbitrary two-flavor multitrace two-point function under the actual
product Gaussian measure, not just its leading planar term. -/
theorem measured_two_flavor (f g : Fin n → Bool) (s t : TraceType n) :
    Gaussian.inner (operator (N:=N) f s) (operator g t) =
      ∑ p : TraceType n, if g ∘ p = f then (N:ℂ)^(ColorLoops.cycles (ColorLoops.loopPerm s t p)) else 0 := by
  simp_rw [Gaussian.inner, eval_operator, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ =>
      Gaussian.integrable_wave (wordExponent (tagged f s u)) (wordExponent (tagged g t v))))]
  simp_rw [integral_finsetSum _ (fun v _ => Gaussian.integrable_wave _ (wordExponent (tagged g t v))),
    MeasuredWick.word_expectation, symCount, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero]
  conv_lhs =>
    enter [2, u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun p _ => match_sum f g s t p)

/-- The factor in the preceding theorem is equivalently summed over actual
opposite-site perfect Wick matchings in the imported, flavor-independent 4/3
inventory. No old propagator normalization, flux, or one-loop operator is used. -/
theorem measured_actual_sewings (f g : Fin n → Bool) (s t : TraceType n) :
    Gaussian.inner (operator (N:=N) f s) (operator g t) =
      ∑ m : {m : Equiv.Perm (NullSlots n) // CrossMatch m},
        let p := (crossSewingEquiv n).symm m
        if g ∘ p = f then (N:ℂ)^(ColorLoops.cycles (ColorLoops.loopPerm s t p)) else 0 := by
  rw [measured_two_flavor, ← Equiv.sum_comp (crossSewingEquiv n)]
  simp

end AdS5CFT4.Perturbative.TwoFlavorWick
#print axioms AdS5CFT4.Perturbative.TwoFlavorWick.measured_actual_sewings
