import AdS5CFT4.SUSY.BMNGravitonAnnihilation
import AdS5CFT4.SUSY.BMNCohomologyCertificateValue
/-! In the selected classical SU(2) BMN complex, the actual threshold
cocycle is not in the algebra of quadratic graviton representatives,
even modulo arbitrary Q-exact operators. The representative
identification is the physical S₂ input from Choi et al.,
arXiv:2304.10155, Sec. 2, Eq. (3.10), App. C.1. We prove a stronger
obstruction in the actual polynomial/exterior algebra, not using
faithfulness of the commuting Cartan restriction. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology

/-- A polynomial in arbitrary homogeneous quadratic words. This allows
more operators than the actual 17 standard S₂ generators (including
noninvariant and nonclosed ones); the obstruction therefore excludes
the physical algebra as well. -/
inductive QuadraticProduct:A→Prop
 | zero:QuadraticProduct 0
 | unit:QuadraticProduct (markedWord 0 [] [])
 | letter(m:Exp)(b o:List Slot)
    (h:(∑j:I,m j)+b.length+o.length=2):QuadraticProduct (markedWord m b o)
 | add {a b:A}:QuadraticProduct a→QuadraticProduct b→QuadraticProduct (a+b)
 | smul(c:ℂ){a:A}:QuadraticProduct a→QuadraticProduct ((MvPolynomial.C c:R) • a)
 | mul{a b:A}:QuadraticProduct a→QuadraticProduct b→QuadraticProduct (prod a b)

theorem quadratic_even {a:A} (h:QuadraticProduct a):EvenZeroF a:=by
  induction h with
  | zero=>exact .zero
  | unit=>apply EvenZeroF.word; intro; decide
  | letter m b o h=>exact actual_quadratic_word m b o h
  | add _ _ ha hb=>exact .add ha hb
  | smul c _ ha=>exact .smul c ha
  | mul _ _ ha hb=>exact evenZeroF_mul ha hb

/-- Exact on all preimages, including f-dependent ones. No assumed
basis for Q-cohomology, no index subtraction and no Cartan injectivity. -/
theorem threshold_outside_even (g x:A)(hg:EvenZeroF g):
    threshold≠g+Q x:=by
  intro h
  have H:=congrArg certMark h
  rw [true_threshold_value,map_add,certMark_evenZeroF hg,certMark_exact,add_zero] at H
  norm_num at H

theorem actual_threshold_nongraviton:
    Q threshold=0 ∧ ¬∃g x:A,QuadraticProduct g ∧ threshold=g+Q x:=by
  refine ⟨full_threshold_closed,?_⟩
  rintro ⟨g,x,hg,h⟩
  exact threshold_outside_even g x (quadratic_even hg) h

#print axioms quadratic_even
#print axioms threshold_outside_even
#print axioms actual_threshold_nongraviton
end AdS5CFT4.SUSY.BMNCohomology
