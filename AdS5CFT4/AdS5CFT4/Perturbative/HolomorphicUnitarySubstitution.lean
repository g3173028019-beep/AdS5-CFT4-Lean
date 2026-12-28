import AdS5CFT4.Perturbative.HolomorphicFtermQuotient
import AdS5CFT4.Perturbative.PPWaveTranslation
/-! # Actual Gaussian inner product under a finite unitary coordinate change

Prove an isometry by the measured creation/differentiation adjoint and
the unitary row relation. No invariance of a hypothetical gauge-fixed
Gaussian measure is assumed. This applies to arbitrary complex
polynomials, including all mixed scalar color entries.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicUnitary
open MvPolynomial Matrix Finset
open AdS5CFT4.Protected.Gaussian (inner inner_coeff multiplicity)
open BargmannTransport
open scoped ComplexConjugate
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev P (α : Type*) := MvPolynomial α ℂ

def image (A : Matrix α α ℂ) (i : α) : P α := ∑ j,C (A i j)*X j
def T (A : Matrix α α ℂ) : P α →ₐ[ℂ] P α := aeval (image A)

theorem T_X (A : Matrix α α ℂ) (i : α) : T A (X i)=image A i := aeval_X _ _
@[simp] theorem T_C (A : Matrix α α ℂ) (a : ℂ) : T A (C a)=C a := aeval_C _ _

def rowUnit (A : Matrix α α ℂ) : Prop :=
  ∀ i k,∑ j,conj (A i j)*A k j=if i=k then 1 else 0

def D (A : Matrix α α ℂ) (i : α) (p : P α) : P α :=
  ∑ j,C (conj (A i j))*pderiv j p

theorem D_add (A : Matrix α α ℂ) (i : α) (p q : P α) :
    D A i (p+q)=D A i p+D A i q := by
  simp [D,map_add,mul_add,Finset.sum_add_distrib]

theorem D_mul (A : Matrix α α ℂ) (i : α) (p q : P α) :
    D A i (p*q)=D A i p*q+p*D A i q := by
  have E (j : α) : C (conj (A i j))*(pderiv j p*q+p*pderiv j q)=
      (C (conj (A i j))*pderiv j p)*q+p*(C (conj (A i j))*pderiv j q) := by ring
  simp only [D,pderiv_mul,E,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

theorem pderiv_image (A : Matrix α α ℂ) (k j : α) :
    pderiv j (image A k)=C (A k j) := by
  simp [image,pderiv_C_mul,pderiv_X,Pi.single_apply,mul_ite]

theorem D_T_X (A : Matrix α α ℂ) (hA : rowUnit A) (i k : α) :
    D A i (T A (X k))=T A (pderiv i (X k)) := by
  rw [T_X]
  simp only [D,pderiv_image,←map_mul,←map_sum,hA i k,pderiv_X,Pi.single_apply]
  by_cases h : i=k
  · simp [h]
  · simp [h,Ne.symm h]

theorem D_T (A : Matrix α α ℂ) (hA : rowUnit A) (i : α) (p : P α) :
    D A i (T A p)=T A (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [D]
  | add p q hp hq => rw [map_add,D_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,D_mul,hp,D_T_X A hA,pderiv_mul,map_add,map_mul,map_mul]

private theorem scalar_left (c : ℂ) (p q : P α) :
    inner (C c*p) q=conj c*inner p q := by
  rw [←inner_conj q (C c*p),PPWave.gram_scalar_right,map_mul,inner_conj]

theorem weighted_adjoint (A : Matrix α α ℂ) (i : α) (p q : P α) :
    inner (T A (X i)*p) q=inner p (D A i q) := by
  rw [T_X]
  simp only [image,D,Finset.sum_mul,mul_assoc,inner_sum_left,scalar_left,
    actual_adjoint,inner_sum_right,PPWave.gram_scalar_right]

theorem constant_T (A : Matrix α α ℂ) (p : P α) :
    constantCoeff (T A p)=constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [T_X,image]

private theorem inner_const (a : ℂ) (q : P α) :
    inner (C a) q=conj a*constantCoeff q := by
  classical
  by_cases h : a=0
  · simp [h,inner_coeff]
  · rw [inner_coeff,support_C,if_neg h]
    simp [coeff_zero_C,constantCoeff_eq,AdS5CFT4.Protected.Gaussian.multiplicity]

/-- Entire actual Wick metric invariant, proved by induction on p
and moving one transformed creation to the other slot. -/
theorem actual_isometry (A : Matrix α α ℂ) (hA : rowUnit A) (p q : P α) :
    inner (T A p) (T A q)=inner p q := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a => rw [T_C,inner_const,constant_T,inner_const]
  | add p r hp hr =>
    rw [map_add,BargmannTransport.inner_add_left,hp,hr,BargmannTransport.inner_add_left]
  | mul_X p j hp =>
    rw [map_mul,mul_comm (T A p) (T A (X j)),weighted_adjoint,D_T A hA,hp,
      mul_comm p (X j),actual_adjoint]

#print axioms D_T
#print axioms actual_isometry
end AdS5CFT4.Perturbative.HolomorphicUnitary
