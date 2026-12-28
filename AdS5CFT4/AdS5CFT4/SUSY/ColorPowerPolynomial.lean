import AdS5CFT4.SUSY.ColorOrbitHistogram
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Matrix.Basis
/-! True polynomial readout of the tensor-power linear span.
At an arbitrary matrix A, the polynomial associated to a
linear functional evaluates exactly on A^⊗m; its individual
coefficients are sums over the genuine paired-color histogram. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset MvPolynomial
open scoped Classical BigOperators

def pairUnit {N m:ℕ} (p:PairWord N m) : ColorTensor N m := Matrix.single p.1 p.2 1

def powerSpan (N m:ℕ) : Submodule ℂ (ColorTensor N m) :=
  Submodule.span ℂ (Set.range (tensorPower (N:=N) (m:=m)))

lemma tensor_expand {N m:ℕ} (T:ColorTensor N m) :
    T=∑p:PairWord N m,T p.1 p.2 • pairUnit p := by
  rw [Fintype.sum_prod_type]
  conv_lhs=>rw [matrix_eq_sum_single T]
  simp [pairUnit,Matrix.smul_single]

lemma prod_X_hist {N m:ℕ} (p:PairWord N m) :
    (∏i:Fin m,X (pairAt p i):MvPolynomial (Fin N×Fin N) ℂ)=monomial (histogram p) 1 := by
  unfold histogram
  induction (univ:Finset (Fin m)) using Finset.induction_on with
  | empty=>simp [monomial_zero]
  | insert i s hi IH=>rw [prod_insert hi,sum_insert hi,IH,X,monomial_mul_monomial,one_mul]

def orbitPoly {N m:ℕ} (φ:ColorTensor N m→ₗ[ℂ]ℂ) : MvPolynomial (Fin N×Fin N) ℂ :=
  ∑p:PairWord N m,C (φ (pairUnit p))*monomial (histogram p) 1

theorem eval_orbitPoly {N m:ℕ} (φ:ColorTensor N m→ₗ[ℂ]ℂ) (z:Fin N×Fin N→ℂ) :
    MvPolynomial.eval z (orbitPoly φ)=φ (tensorPower (m:=m) (Matrix.of fun i j=>z (i,j))) := by
  conv_rhs=>rw [tensor_expand (tensorPower (m:=m) (Matrix.of fun i j=>z (i,j)))]
  simp only [orbitPoly,map_sum,map_mul,eval_C,map_smul,smul_eq_mul,←prod_X_hist,eval_prod,eval_X,tensorPower,Matrix.of_apply,pairAt]
  congr 1
  funext p
  ring

theorem orbitPoly_zero {N m:ℕ} (φ:ColorTensor N m→ₗ[ℂ]ℂ)
    (H:φ∈(powerSpan N m).dualAnnihilator) : orbitPoly φ=0 := by
  apply MvPolynomial.funext
  intro z
  rw [eval_orbitPoly,map_zero]
  exact (Submodule.mem_dualAnnihilator _).mp H _ (Submodule.subset_span ⟨_,rfl⟩)

theorem coeff_orbitPoly {N m:ℕ} (φ:ColorTensor N m→ₗ[ℂ]ℂ) (d:(Fin N×Fin N)→₀ℕ) :
    (orbitPoly φ).coeff d=∑p∈univ.filter (fun p:PairWord N m=>histogram p=d),φ (pairUnit p) := by
  simp only [orbitPoly,coeff_sum,coeff_C_mul,coeff_monomial,mul_ite,mul_one,mul_zero,sum_filter]
  simp [eq_comm]

#print axioms eval_orbitPoly
#print axioms orbitPoly_zero
#print axioms coeff_orbitPoly
end AdS5CFT4.SUSY.StableColor
