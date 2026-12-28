import AdS5CFT4.Protected.S5SpectralFischerDecomposition
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
/-! Genuine complete harmonic-function span on the actual real
round S5. Literal coordinates separate points and the polynomial
restriction algebra is conjugation-stable; real compact
Stone–Weierstrass density plus the actual Fischer decomposition
give uniform density of finite harmonic sums, and then density in
the actual round surface L². This does not construct the domain
of every closed Laplace operator or identify interacting CFT states
with this function space. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Spectral
open KK.Polarization MixedExchange RoundFive RoundFive.GeneralMoment MvPolynomial Finset
open MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal
def polynomialStar:StarSubalgebra ℂ CF where
 toSubalgebra:=evalCF.range
 star_mem':=by
   rintro _ ⟨p,rfl⟩
   refine ⟨conjPoly p,?_⟩
   ext s
   change evalCF (conjPoly p) s=conj (evalCF p s)
   rw [evalCF_at,real_eval_conj]
   change conj (eval (real6 s) p)=conj (evalCF p s)
   rw [evalCF_at]
theorem actual_coordinates_separate(s t:RoundFive.S)(h:s≠t):∃i:Axis,real6 s i≠real6 t i:=by
 by_contra! H
 apply h
 apply Subtype.ext
 ext i
 fin_cases i
 · apply Complex.ext
   · simpa [real6] using congrArg Complex.re (H 0)
   · simpa [real6] using congrArg Complex.re (H 1)
 · apply Complex.ext
   · simpa [real6] using congrArg Complex.re (H 2)
   · simpa [real6] using congrArg Complex.re (H 3)
 · apply Complex.ext
   · simpa [real6] using congrArg Complex.re (H 4)
   · simpa [real6] using congrArg Complex.re (H 5)
theorem actual_polynomial_separates:polynomialStar.SeparatesPoints:=by
 intro s t h
 obtain ⟨i,hi⟩:=actual_coordinates_separate s t h
 refine ⟨_,⟨evalCF (X i),⟨X i,rfl⟩,rfl⟩,?_⟩
 change evalCF (X i) s≠evalCF (X i) t
 rw [evalCF_at,evalCF_at,eval_X,eval_X]
 exact hi
theorem actual_polynomial_uniform_dense:Dense (polynomialStar:Set CF):=by
 rw [dense_iff_closure_eq,←StarSubalgebra.topologicalClosure_coe,
   ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints polynomialStar actual_polynomial_separates]
 rfl
theorem actual_harmonic_uniform_dense:Dense (harmonicFunctionsSpan:Set CF):=by
 apply actual_polynomial_uniform_dense.mono
 rintro _ ⟨p,rfl⟩
 exact every_polynomial_in_span p
theorem actual_harmonic_L2_dense:
 DenseRange (fun f:harmonicFunctionsSpan=>
   ContinuousMap.toLp (2:ℝ≥0∞) angular ℂ f.val):=by
 letI:Fact (1≤(2:ℝ≥0∞)):=⟨by norm_num⟩
 have H:DenseRange ((↑):harmonicFunctionsSpan→CF):=by
   change Dense (range ((↑):harmonicFunctionsSpan→CF))
   rw [Subtype.range_coe]
   exact actual_harmonic_uniform_dense
 have W:DenseRange (ContinuousMap.toLp (2:ℝ≥0∞) angular ℂ:CF→L[ℂ] Lp ℂ 2 angular):=
   ContinuousMap.toLp_denseRange (𝕜:=ℂ) ℂ angular (by norm_num)
 exact W.comp H (ContinuousLinearMap.continuous _)
end AdS5CFT4.Protected.S5Spectral
#print axioms AdS5CFT4.Protected.S5Spectral.actual_harmonic_uniform_dense
#print axioms AdS5CFT4.Protected.S5Spectral.actual_harmonic_L2_dense
