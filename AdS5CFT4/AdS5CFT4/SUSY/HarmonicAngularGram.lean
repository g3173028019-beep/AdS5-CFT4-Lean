import AdS5CFT4.SUSY.HarmonicRotationIsometry
import AdS5CFT4.SUSY.HarmonicPhysicalGram
import AdS5CFT4.SUSY.HarmonicIntegratedOperator
/-! The physical angular operator is genuinely self-adjoint and
nonnegative in the measured positive Fock Gram. Physical
central projection kills odd-migration amplitudes, so the
projected rotation at −θ equals that at θ. Positivity follows
from actual isometry and squared distance, not coefficient signs. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset AdS5CFT4.Perturbative.HarmonicCut
open scoped Classical BigOperators

lemma even_migration_coef {xs:List Leg} {y:Sites} (θ:ℝ) (hy:y∈otherChoices xs)
    (P:AdS5CFT4.Perturbative.HarmonicCut.physical xs)
    (Q:AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y)) :
    coef (-θ) xs y=coef θ xs y := by
  obtain ⟨p,q,hp,hq⟩:=other_moves_even xs y hy P Q
  rw [marked_word,marked_word]
  change (-1:ℂ)^leftMoves xs y*(Real.sin (-θ):ℂ)^moves xs y*(Real.cos (-θ):ℂ)^stay xs y=
    (-1:ℂ)^leftMoves xs y*(Real.sin θ:ℂ)^moves xs y*(Real.cos θ:ℂ)^stay xs y
  rw [hp]
  simp only [Real.sin_neg,Real.cos_neg,Complex.ofReal_neg,pow_mul,neg_sq]

lemma angular_even_word (θ:ℝ) (xs:List Leg) (P:AdS5CFT4.Perturbative.HarmonicCut.physical xs):
    angular (-θ) (wordVal xs)=angular θ (wordVal xs) := by
  have S:(∑y∈otherChoices xs,coef (-θ) xs y •
      (if AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y) then wordVal (reassign xs y) else 0))=
    ∑y∈otherChoices xs,coef θ xs y •
      (if AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y) then wordVal (reassign xs y) else 0) := by
    apply sum_congr rfl
    intro y hy
    by_cases Q:AdS5CFT4.Perturbative.HarmonicCut.physical (reassign xs y)
    · rw [if_pos Q,even_migration_coef θ hy P Q]
    · simp [Q]
  rw [actual_split_angular (-θ) _ P,actual_split_angular θ _ P,Real.cos_neg,S]

theorem angular_even (θ:ℝ):angular (-θ)=angular θ := by
  apply basis.ext
  intro o
  by_cases P:AdS5CFT4.Perturbative.HarmonicCut.physical (basisWord o)
  · rw [←actual_basis_word]
    exact angular_even_word θ _ P
  · rw [nonphysical_angular_zero (-θ) _ P,nonphysical_angular_zero θ _ P]

theorem angular_Adj (θ:ℝ):Adj (angular θ) (angular θ) := by
  have I:Adj (1:PairOp) 1:=by intro u v;rfl
  have H:=Adj_mul (Adj_mul physical_Adj (Adj_sub I (rotation_Adj θ))) physical_Adj
  change Adj (angular θ) (physical*((1-T (-θ))*physical)) at H
  rw [←mul_assoc,←show angular (-θ)=physical*(1-T (-θ))*physical from rfl,angular_even] at H
  exact H

theorem angular_nonneg (θ:ℝ) (v:PairFock):0≤(gram v (angular θ v)).re := by
  let u:=physical v
  have E:gram v (angular θ v)=gram u (u-T θ u) := by
    unfold angular
    change gram v (physical ((1-T θ) u))=_
    rw [←physical_Adj]
    rfl
  rw [E]
  have D:=gram_nonneg (u-T θ u)
  rw [gram_sub_left,gram_sub_right,gram_sub_right,rotation_isometry] at D
  have R:(gram (T θ u) u).re=(gram u (T θ u)).re := by
    rw [←gram_hermitian u (T θ u)]
    simp [Complex.star_def]
  rw [gram_sub_right]
  simp only [Complex.sub_re,R] at D ⊢
  linarith

#print axioms angular_even
#print axioms angular_Adj
#print axioms angular_nonneg
end AdS5CFT4.SUSY.HarmonicPair
