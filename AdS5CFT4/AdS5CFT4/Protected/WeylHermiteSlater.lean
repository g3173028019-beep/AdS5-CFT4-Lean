import AdS5CFT4.Protected.NormalHermiteMeasure
import AdS5CFT4.Localization.ChiralFermiNorm
import AdS5CFT4.Moduli.LLMAllYoungMetric
import AdS4CFT3.D4FluxActualSchurChamberBasis
/-! # Real Wick transformation of every antisymmetric polynomial
An arbitrary alternating trace wave is expanded in genuine finite Slater
determinants. Tensor Hermites transform each monomial Slater determinant
into the Hermite-orbital Slater determinant. Thus its vanishing on each
coincidence face is pointwise, without a null-set prescription. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.Weyl
open MvPolynomial Finset Matrix
open AdS5CFT4.Localization
open AdS4CFT3.D4FluxActualSchurQuotient (numerator sea)
open AdS4CFT3.D4FluxActualSchurChamberBasis (numerator_expansion chamber_expansion chamber)
open AdS4CFT3.D4FluxActualAlternatingCoefficientChamber (Alternating exponent exponent_entry signC)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open scoped Classical
variable {κ:Type*}[Fintype κ] {N:ℕ}
lemma add (p q:MvPolynomial κ ℂ)(u:κ→ℝ):wick (p+q) u=wick p u+wick q u:=by
 classical
 let U:=p.support∪q.support
 have ext (f:MvPolynomial κ ℂ)(hf:f.support⊆U):wick f u=∑d∈U,f.coeff d*chaos d u:=
   sum_subset hf (fun d _ h=>by rw [notMem_support_iff.mp h,zero_mul])
 rw [ext (p+q) (MvPolynomial.support_add),ext p subset_union_left,ext q subset_union_right]
 simp only [MvPolynomial.coeff_add,add_mul,sum_add_distrib]
lemma mon (d:κ→₀ℕ)(c:ℂ)(u:κ→ℝ):wick (monomial d c) u=c*chaos d u:=by
 classical
 by_cases h:c=0
 · subst c;simp [wick]
 · simp [wick,support_monomial,h,coeff_monomial]
lemma scalar(c:ℂ)(p:MvPolynomial κ ℂ)(u:κ→ℝ):wick (C c*p) u=c*wick p u:=by
 induction p using MvPolynomial.induction_on' with
 | monomial d b=>rw [C_mul_monomial,mon,mon];ring
 | add p q hp hq=>rw [mul_add,add,add,hp,hq,mul_add]
lemma sum {α:Type*}(s:Finset α)(p:α→MvPolynomial κ ℂ)(u:κ→ℝ):wick (∑i∈s,p i) u=∑i∈s,wick (p i) u:=by
 classical
 induction s using Finset.induction with
 | empty=>simp [wick]
 | insert i s h ih=>simp [h,add,ih]
theorem slater(k:Fin N→ℕ)(u:Fin N→ℝ):
 wick (numerator k) u=(ChiralSlater.S (ChiralSlater.wave k) u:ℂ):=by
 rw [numerator_expansion,sum,ChiralSlater.expansion,Complex.ofReal_sum]
 apply sum_congr rfl;intro π _
 simp [mon,chaos,exponent_entry,signC,eps,h,ChiralSlater.wave,WilsonMultiplicative.hfun]
lemma vacuum(u:Fin N→ℝ):wick (sea N) u=((vandermonde u).det:ℂ):=by
 rw [sea,slater];exact_mod_cast ChiralSlater.vacuum u
lemma vanishes {p:P N}(hp:Alternating p)(u:Fin N→ℝ)(hz:(vandermonde u).det=0):wick p u=0:=by
 calc
  wick p u=wick (∑d∈chamber p,C (p.coeff d)*numerator (fun i=>d i)) u:=congrArg (fun v=>wick v u) (chamber_expansion p hp)
  _=0:=by
    rw [sum];apply sum_eq_zero;intro d _
    rw [scalar,slater,ChiralFermiNorm.collision u (by rwa [ChiralSlater.vacuum])]
    simp
end AdS5CFT4.Protected.WickReal.Weyl
#print axioms AdS5CFT4.Protected.WickReal.Weyl.slater
#print axioms AdS5CFT4.Protected.WickReal.Weyl.vanishes
