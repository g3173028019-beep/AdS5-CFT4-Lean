import AdS5CFT4.Perturbative.HolomorphicUnitarySubstitution
/-! # Gaussian adjoint of a Hermitian linear coordinate substitution

In contrast to the earlier unitary change of coordinates, this is allowed
to be a singular projector. Derive the chain rule and adjoint on the
entire measured Gaussian polynomial space. This is needed for the
physical SU(N) trace-free propagator, not a U(N) isometry assertion.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicUnitary
open MvPolynomial Matrix Finset
open AdS5CFT4.Protected.Gaussian (inner inner_coeff multiplicity)
open BargmannTransport
open scoped ComplexConjugate
variable {α : Type*} [Fintype α] [DecidableEq α]

def hermitianCoef (A : Matrix α α ℂ) : Prop :=
  ∀ i j,A j i=conj (A i j)

theorem pderiv_T (A : Matrix α α ℂ) (hA : hermitianCoef A)
    (i : α) (p : P α) :
    pderiv i (T A p)=T A (D A i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [D]
  | add p q hp hq => rw [map_add,map_add,hp,hq,D_add,map_add]
  | mul_X p j hp =>
    have J : D A i (X j)=C (conj (A i j)) := by
      simp [D,pderiv_X,Pi.single_apply,mul_ite]
    rw [map_mul,pderiv_mul,hp,T_X,pderiv_image,D_mul,J,map_add,map_mul,map_mul,T_C,
      ←hA i j,T_X]

private theorem inner_const (a : ℂ) (q : P α) :
    inner (C a) q=conj a*constantCoeff q := by
  classical
  by_cases h : a=0
  · simp [h,inner_coeff]
  · rw [inner_coeff,support_C,if_neg h]
    simp [coeff_zero_C,constantCoeff_eq,AdS5CFT4.Protected.Gaussian.multiplicity]

theorem hermitian_substitution (A : Matrix α α ℂ) (hA : hermitianCoef A)
    (p q : P α) : inner (T A p) q=inner p (T A q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a => rw [T_C,inner_const,inner_const,constant_T]
  | add p r hp hr =>
    rw [map_add,BargmannTransport.inner_add_left,hp,hr,BargmannTransport.inner_add_left]
  | mul_X p j hp =>
    rw [map_mul,mul_comm (T A p) (T A (X j)),weighted_adjoint,hp,
      ←pderiv_T A hA,mul_comm p (X j),actual_adjoint]

theorem projected_inner (A : Matrix α α ℂ) (hA : hermitianCoef A)
    (hP : ∀ p,T A (T A p)=T A p) (p q : P α) :
    inner (T A p) (T A q)=inner p (T A q) := by
  rw [hermitian_substitution A hA,hP]

#print axioms pderiv_T
#print axioms hermitian_substitution
#print axioms projected_inner
end AdS5CFT4.Perturbative.HolomorphicUnitary
