import AdS5CFT4.SUSY.SU2HolomorphicFlavorCentral

/-! Genuine positive Gaussian metric on the independent
Pauli coordinates. Actual flavor derivative transfer
E_ab has adjoint E_ba, so restricting to any invariant
finite-degree trace space gives the compact u(3) real
form, not just an abstract complex character. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Protected.Gaussian
open AdS5CFT4.Perturbative.BargmannTransport
open MvPolynomial Finset
open scoped BigOperators ComplexConjugate
variable {F:Type*}[Fintype F][DecidableEq F]

lemma deriv_adj(i:F×Fin 3)(p q:V F):
    inner (pderiv i p) q=inner p (X i*q):=by
  have H:=congrArg conj (actual_adjoint i q p)
  rw [inner_conj,inner_conj] at H
  exact H.symm

theorem actual_flavor_adjoint(a b:F)(p q:V F):
    inner (flavorE a b p) q=inner p (flavorE b a q):=by
  unfold flavorE
  simp_rw [inner_sum_left,inner_sum_right,actual_adjoint,deriv_adj]

theorem actual_flavor_positive(p:V F)(P:p≠0):0<(inner p p).re:=self_pos p P

#print axioms actual_flavor_adjoint
#print axioms actual_flavor_positive
end AdS5CFT4.SUSY.SU2Holomorphic
