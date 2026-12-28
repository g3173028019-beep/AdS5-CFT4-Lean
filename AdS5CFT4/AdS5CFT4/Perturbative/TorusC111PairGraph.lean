import AdS5CFT4.Perturbative.TorusC111TripleDerivative
/-! Genuine two-independent-momentum parametrization of the
absolutely summable C111 lattice. No restriction is applied to
the physical modulus τ beyond y>0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex Real
open scoped UpperHalfPlane

theorem realGreenCoeff_zero(z:ℍ):realGreenCoeff z 0=0:=by
  unfold realGreenCoeff latticeNorm
  simp

theorem closed_trip_eq(z:ℍ)(p q:Labels):
    tripleXY p q z.re z.im=
      realGreenCoeff z p*realGreenCoeff z q*realGreenCoeff z (thirdLabel p q):=by
  classical
  unfold tripleXY
  by_cases R:regularPair p q
  · simp [R,label_coeff_eq]
  · rw [if_neg R]
    by_contra H
    have A:p≠0:=by intro E;subst p;simp [realGreenCoeff_zero] at H
    have B:q≠0:=by intro E;subst q;simp [realGreenCoeff_zero] at H
    have C:thirdLabel p q≠0:=by
      intro E
      simp [E,realGreenCoeff_zero] at H
    exact R ⟨A,B,C⟩

theorem closed_trip_nonneg(z:ℍ)(p q:Labels):0≤tripleXY p q z.re z.im:=by
  rw [closed_trip_eq]
  exact mul_nonneg (mul_nonneg (realGreenCoeff_nonneg z _) (realGreenCoeff_nonneg z _))
    (realGreenCoeff_nonneg z _)

theorem collapse_triple(z:ℍ)(p q:Labels):
    (∑' r:Labels,tripleWeight (realGreenCoeff z) (p,q,r))=tripleXY p q z.re z.im:=by
  have H(r:Labels):(p+q+r=0)↔r=thirdLabel p q:=by
    constructor
    · exact eq_neg_of_add_eq_zero_right
    · intro E
      simp [thirdLabel,E]
  change (∑' r:Labels,if p+q+r=0 then
    realGreenCoeff z p*realGreenCoeff z q*realGreenCoeff z r else 0)=_
  simp_rw [H]
  rw [tsum_ite_eq,closed_trip_eq]

def pairGraph(x y:ℝ):ℝ:=∑' p:Labels×Labels,tripleXY p.1 p.2 x y

theorem reassoc_trip_summable(z:ℍ):
    Summable (fun k:(Labels×Labels)×Labels=>tripleWeight (realGreenCoeff z) (k.1.1,k.1.2,k.2)):=by
  exact (Equiv.prodAssoc Labels Labels Labels).summable_iff.mpr (triple_lattice_summable z)

theorem pairGraph_summable(z:ℍ):Summable (fun p:Labels×Labels=>tripleXY p.1 p.2 z.re z.im):=by
  have S:=reassoc_trip_summable z
  have H:=((summable_prod_of_nonneg (fun k:(Labels×Labels)×Labels=>
    tripleWeight_nonneg z (k.1.1,k.1.2,k.2))).mp S).2
  simp_rw [collapse_triple] at H
  exact H

theorem pairGraph_eq(z:ℍ):pairGraph z.re z.im=c111 z:=by
  have H:=(Equiv.prodAssoc Labels Labels Labels).tsum_eq (tripleWeight (realGreenCoeff z))
  change (∑' k:(Labels×Labels)×Labels,tripleWeight (realGreenCoeff z) (k.1.1,k.1.2,k.2))=c111 z at H
  rw [(reassoc_trip_summable z).tsum_prod] at H
  simp_rw [collapse_triple] at H
  exact H

#print axioms pairGraph_summable
#print axioms pairGraph_eq
end AdS5CFT4.Perturbative.Torus
