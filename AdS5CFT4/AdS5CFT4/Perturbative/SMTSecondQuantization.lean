import AdS5CFT4.Perturbative.PPWaveTranslation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Actual finite-coordinate Bargmann oscillator current.
A one-body color/mode transformation A is second-quantized
as Σ A_ij X_i ∂_j. The exact normal-order correction of
two such currents is Σ (AB)_ij X_i ∂_j, derived by the
literal derivative product rule. This is the tool for the
physical finite-N q_l current, not an assumed normal-order
self-energy formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.Gaussian
open BargmannTransport
open scoped ComplexConjugate
variable {α:Type*}[Fintype α][DecidableEq α]

abbrev P(α:Type*):=MvPolynomial α ℂ

def lift1(A:Matrix α α ℂ)(p:P α):P α:=
  ∑i,∑j,C (A i j)*X i*pderiv j p

def lift2(A B:Matrix α α ℂ)(p:P α):P α:=
  ∑i,∑j,∑k,∑l,C (A i j)*C (B k l)*X i*X k*pderiv j (pderiv l p)

theorem bilinear_adjoint(i j:α)(p q:P α):
    inner (X i*pderiv j p) q=inner p (X j*pderiv i q):=by
  rw [actual_adjoint,←inner_conj (X j*pderiv i q) p,actual_adjoint,inner_conj]

private theorem scalarL(c:ℂ)(p q:P α):
    inner (C c*p) q=conj c*inner p q:=by
  rw [←inner_conj,PPWave.gram_scalar_right,map_mul,inner_conj]

theorem lift1_adjoint(A:Matrix α α ℂ)(p q:P α):
    inner (lift1 A p) q=inner p (lift1 Aᴴ q):=by
  unfold lift1
  simp only [inner_sum_left,inner_sum_right,mul_assoc,scalarL,bilinear_adjoint,
    PPWave.gram_scalar_right,Matrix.conjTranspose_apply,Complex.star_def]
  rw [Finset.sum_comm]

theorem scalar_product_term(A B:Matrix α α ℂ)(i j k l:α)(p:P α):
    C (A i j)*X i*pderiv j (C (B k l)*X k*pderiv l p)=
      C (A i j)*C (B k l)*X i*X k*pderiv j (pderiv l p)+
        (if j=k then C (A i j)*C (B k l)*X i*pderiv l p else 0):=by
  by_cases H:j=k
  · subst k
    simp [pderiv_mul,pderiv_C_mul]
    ring
  · simp [pderiv_mul,pderiv_C_mul,pderiv_X,Pi.single_apply,H,Ne.symm H]
    ring

theorem exact_lift_product(A B:Matrix α α ℂ)(p:P α):
    lift1 A (lift1 B p)=lift2 A B p+lift1 (A*B) p:=by
  unfold lift1 lift2
  simp only [map_sum,Finset.mul_sum,scalar_product_term,Finset.sum_add_distrib]
  congr 1
  have D(i j:α):(∑k:α,∑l:α,if j=k then C (A i j)*C (B k l)*X i*pderiv l p else 0)=
      ∑l:α,C (A i j)*C (B j l)*X i*pderiv l p:=by
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  simp_rw [D]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Matrix.mul_apply,map_sum,map_mul,Finset.sum_mul]

theorem lift1_add(A B:Matrix α α ℂ)(p:P α):
    lift1 (A+B) p=lift1 A p+lift1 B p:=by
  simp [lift1,Matrix.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem lift1_sum {β:Type*}(S:Finset β)(A:β→Matrix α α ℂ)(p:P α):
    lift1 (∑i∈S,A i) p=∑i∈S,lift1 (A i) p:=by
  classical
  induction S using Finset.induction with
  | empty=>simp [lift1]
  | insert i S hi ih=>simp [hi,lift1_add,ih]

theorem lift_positive(A:Matrix α α ℂ)(p:P α):
    inner p (lift1 Aᴴ (lift1 A p))=inner (lift1 A p) (lift1 A p):=by
  rw [lift1_adjoint]

theorem lift_nonnegative(A:Matrix α α ℂ)(p:P α):
    0≤(inner p (lift1 Aᴴ (lift1 A p))).re:=by
  rw [lift_positive,inner_norm,Complex.ofReal_re]
  positivity

#print axioms lift1_adjoint
#print axioms exact_lift_product
#print axioms lift_nonnegative
end AdS5CFT4.Perturbative.SMT
