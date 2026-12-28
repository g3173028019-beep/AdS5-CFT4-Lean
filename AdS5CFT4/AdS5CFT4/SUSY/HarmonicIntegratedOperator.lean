import AdS5CFT4.SUSY.HarmonicIntegratedBasisWord
import AdS5CFT4.SUSY.HarmonicIntegratedTest
import Mathlib.LinearAlgebra.Dual.Lemmas
/-! The full algebraic two-singleton angular operator exists on
the original polynomial/exterior Fock. Each input has finite
occupation support; integration is via the actual basis and
continuous scalar tests, not a fictitious infinite-dimensional
norm or termwise unregularized divergent integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset MeasureTheory
open scoped Classical BigOperators Interval

def integratedH : PairOp :=
  basis.constr ℂ (fun o=>if Perturbative.HarmonicCut.physical (basisWord o) then integratedWord (basisWord o) else 0)

lemma integrated_basis (o:Occ) :
    integratedH (basis o)=if Perturbative.HarmonicCut.physical (basisWord o) then integratedWord (basisWord o) else 0 :=
  basis.constr_basis ℂ _ _

lemma nonphysical_angular_zero (θ:ℝ) (o:Occ)
    (P:¬Perturbative.HarmonicCut.physical (basisWord o)) : angular θ (basis o)=0 := by
  rw [←actual_basis_word o]
  change physical ((1-T θ) (physical (wordVal (basisWord o))))=0
  rw [physical_actual_word,if_neg P,map_zero,map_zero]

lemma weighted_basis_continuous (ℓ:PairFock→ₗ[ℂ]ℂ) (o:Occ) :
    Continuous (fun θ:ℝ=>ℓ (measureW θ • angular θ (basis o))) := by
  by_cases P:Perturbative.HarmonicCut.physical (basisWord o)
  · simp_rw [←actual_basis_word o,actual_regular_angular (basisWord o) P]
    exact regular_test_continuous ℓ _
  · simp_rw [nonphysical_angular_zero _ o P,smul_zero,map_zero]
    exact continuous_const

lemma integrated_basis_test (ℓ:PairFock→ₗ[ℂ]ℂ) (o:Occ) :
    (∫θ:ℝ in (0:ℝ)..Real.pi/2,ℓ (measureW θ • angular θ (basis o)))=ℓ (integratedH (basis o)) := by
  rw [integrated_basis]
  by_cases P:Perturbative.HarmonicCut.physical (basisWord o)
  · rw [if_pos P]
    simpa only [actual_basis_word o] using integrated_word_test ℓ (basisWord o) P
  · simp_rw [if_neg P,nonphysical_angular_zero _ o P,smul_zero,map_zero]
    simp

lemma basis_expansion (x:PairFock) :
    (∑o∈(basis.repr x).support,basis.repr x o • basis o)=x :=
  basis.linearCombination_repr x

lemma weighted_test_expand (ℓ:PairFock→ₗ[ℂ]ℂ) (x:PairFock) (θ:ℝ) :
    ℓ (measureW θ • angular θ x)=
      ∑o∈(basis.repr x).support,basis.repr x o*ℓ (measureW θ • angular θ (basis o)) := by
  conv_lhs=>rw [←basis_expansion x]
  simp only [map_sum,map_smul,smul_sum,smul_eq_mul]
  apply sum_congr rfl
  intro o _
  ring

lemma weighted_test_continuous (ℓ:PairFock→ₗ[ℂ]ℂ) (x:PairFock) :
    Continuous (fun θ:ℝ=>ℓ (measureW θ • angular θ x)) := by
  simp_rw [weighted_test_expand ℓ x]
  exact continuous_finsetSum _ (fun o _=>continuous_const.mul (weighted_basis_continuous ℓ o))

theorem actual_integrated_test (ℓ:PairFock→ₗ[ℂ]ℂ) (x:PairFock) :
    (∫θ:ℝ in (0:ℝ)..Real.pi/2,ℓ (measureW θ • angular θ x))=ℓ (integratedH x) := by
  simp_rw [weighted_test_expand ℓ x]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro o _
    exact (continuous_const.mul (weighted_basis_continuous ℓ o)).intervalIntegrable _ _
  simp_rw [intervalIntegral.integral_const_mul,integrated_basis_test]
  conv_rhs=>rw [←basis_expansion x]
  simp [map_sum,map_smul,smul_eq_mul]

private lemma dual_separate (x y:PairFock) (H:∀ℓ:PairFock→ₗ[ℂ]ℂ,ℓ x=ℓ y) : x=y := by
  by_contra E
  obtain ⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr E)
  exact hℓ (by rw [map_sub,H ℓ,sub_self])

theorem actual_integrated_word (xs:List Leg) (P:Perturbative.HarmonicCut.physical xs) :
    integratedH (wordVal xs)=integratedWord xs := by
  apply dual_separate
  intro ℓ
  rw [←actual_integrated_test,integrated_word_test ℓ xs P]

theorem integrated_global_bilinear (i j:SI) : integratedH*totalE i j=totalE i j*integratedH := by
  apply LinearMap.ext
  intro x
  change integratedH (totalE i j x)=totalE i j (integratedH x)
  apply dual_separate
  intro ℓ
  change ℓ (integratedH (totalE i j x))=(ℓ.comp (totalE i j)) (integratedH x)
  rw [←actual_integrated_test,←actual_integrated_test]
  apply intervalIntegral.integral_congr
  intro θ _
  have H:=congrArg (fun A:PairOp=>A x) (actual_projected_angular_commutes θ i j)
  change angular θ (totalE i j x)=totalE i j (angular θ x) at H
  change ℓ (measureW θ • angular θ (totalE i j x))=(ℓ.comp (totalE i j)) (measureW θ • angular θ x)
  rw [H,LinearMap.comp_apply]
  simp only [map_smul]

#print axioms actual_integrated_test
#print axioms actual_integrated_word
#print axioms integrated_global_bilinear
end AdS5CFT4.SUSY.HarmonicPair
