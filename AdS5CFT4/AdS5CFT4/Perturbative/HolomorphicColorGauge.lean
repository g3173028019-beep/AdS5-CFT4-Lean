import AdS5CFT4.Perturbative.HolomorphicUnitarySubstitution
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
/-! # Actual compact color-conjugation substitution

The original matrix entries transform by U Φ_a U†; the independent
Cartesian Gaussian coordinate vector transforms by the explicit tensor
product U⊗conj U in each flavor. Its row unitarity is calculated, and
the polynomial substitution preserves the literal F-term ideal.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicFterm
open Matrix Finset MvPolynomial
open scoped ComplexConjugate
open HolomorphicUnitary (rowUnit)
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]

def colorUnit (U : Matrix ι ι ℂ) : Prop :=
  U*Uᴴ=1 ∧ Uᴴ*U=1

theorem colorUnit_inv (U : Matrix ι ι ℂ) (hU : colorUnit U) : colorUnit Uᴴ := by
  exact ⟨by simpa using hU.2,by simpa using hU.1⟩

def coef (U : Matrix ι ι ℂ) : Matrix (Coord F ι) (Coord F ι) ℂ :=
  fun c d=>if c.1=d.1 then U c.2.1 d.2.1*conj (U c.2.2 d.2.2) else 0

private theorem actual_row (U : Matrix ι ι ℂ) (h : colorUnit U) (i k : ι) :
    ∑ j,conj (U i j)*U k j=if i=k then 1 else 0 := by
  have E:=congrArg (fun A:Matrix ι ι ℂ=>A k i) h.1
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm,mul_comm] using E

theorem coef_unitary (U : Matrix ι ι ℂ) (h : colorUnit U) : rowUnit (coef (F:=F) U) := by
  intro c d
  rcases c with ⟨a,i,j⟩
  rcases d with ⟨b,k,l⟩
  simp only [Fintype.sum_prod_type,coef]
  by_cases e : a=b
  · subst b
    rw [Finset.sum_eq_single a]
    · simp only [ite_true,map_mul,starRingEnd_self_apply]
      have E (r s : ι) : conj (U i r)*U j s*(U k r*conj (U l s))=
          (conj (U i r)*U k r)*(U j s*conj (U l s)) := by ring
      change ∑ r : ι,∑ s : ι,conj (U i r)*U j s*(U k r*conj (U l s)) = _
      simp_rw [E,←Finset.mul_sum]
      rw [←Finset.sum_mul,actual_row U h i k]
      have J : ∑ s,U j s*conj (U l s)=if j=l then 1 else 0 := by
        simpa [mul_comm,eq_comm] using actual_row U h l j
      rw [J]
      by_cases A : i=k <;> by_cases B : j=l <;> simp [A,B]
    · intro a' _ hn
      simp [Ne.symm hn]
    · simp
  · rw [if_neg (show (a,i,j)≠(b,k,l) from fun H=>e (congrArg Prod.fst H))]
    apply Finset.sum_eq_zero
    intro b' _
    by_cases h' : a=b'
    · have hb : b≠b' := fun hh=>e (h'.trans hh.symm)
      simp [h',hb]
    · simp [h']

def constM (U : Matrix ι ι ℂ) : Matrix ι ι (Poly F ι) := U.map MvPolynomial.C

def gauge (U : Matrix ι ι ℂ) : Poly F ι →ₐ[ℂ] Poly F ι := HolomorphicUnitary.T (coef U)

theorem actual_letter_change (U : Matrix ι ι ℂ) (a : F) :
    (letter (ι:=ι) a).map (gauge U) =
      (constM U : Matrix ι ι (Poly F ι))*letter a*constM Uᴴ := by
  apply Matrix.ext
  intro i j
  change gauge U (X (a,i,j))=_
  rw [gauge,HolomorphicUnitary.T_X]
  simp only [HolomorphicUnitary.image,Fintype.sum_prod_type,coef]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true,constM,Matrix.mul_apply,Matrix.map_apply,letter,
      Matrix.conjTranspose_apply,Finset.sum_mul,←map_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp [map_mul]
    ring
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem constM_inv (U : Matrix ι ι ℂ) (h : colorUnit U) :
    (constM U : Matrix ι ι (Poly F ι))*constM Uᴴ=1 ∧
    (constM Uᴴ : Matrix ι ι (Poly F ι))*constM U=1 := by
  constructor <;> unfold constM <;> rw [←Matrix.map_mul]
  · rw [h.1]
    exact Matrix.map_one (C : ℂ→+* Poly F ι) (map_zero _) (map_one _)
  · rw [h.2]
    exact Matrix.map_one (C : ℂ→+* Poly F ι) (map_zero _) (map_one _)

theorem actual_gauge_isometry (U : Matrix ι ι ℂ) (h : colorUnit U) (p r : Poly F ι) :
    AdS5CFT4.Protected.Gaussian.inner (gauge U p) (gauge U r)=AdS5CFT4.Protected.Gaussian.inner p r :=
  HolomorphicUnitary.actual_isometry _ (coef_unitary U h) p r

#print axioms coef_unitary
#print axioms actual_letter_change
#print axioms actual_gauge_isometry
end AdS5CFT4.Perturbative.HolomorphicFterm
