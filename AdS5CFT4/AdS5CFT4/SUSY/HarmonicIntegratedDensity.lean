import AdS5CFT4.SUSY.HarmonicIntegratedOperator
/-! Integrated operator has precisely the original full signed
oscillator migration coefficients, rather than merely agreeing
on selected off-diagonal transitions. The domain and image
are the actual per-site central-charge-zero subspace. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators Interval
open AdS5CFT4.Perturbative.HarmonicCut

theorem actual_integrated_density (xs:List Leg)
    (P:Perturbative.HarmonicCut.physical xs) :
    integratedH (wordVal xs)=
      ((choices xs.length).map (fun y=>
        (angularCoeff (leftMoves xs y) (rightMoves xs y) (stay xs y):ℂ) • target xs y)).sum := by
  rw [actual_integrated_word xs P,←List.sum_toFinset _ (choices_nodup _),
    ←sum_erase_add _ _ (List.mem_toFinset.mpr (original_in_choices xs))]
  have H:moves xs (originalSites xs)=0 :=
    (moves_eq_zero_iff xs _ (by simp [originalSites])).mpr rfl
  change leftMoves xs (originalSites xs)+rightMoves xs (originalSites xs)=0 at H
  simp only [integratedWord,angularCoeff,H,original_stay,if_true,target,original_reassign,P,otherChoices]
  abel

private lemma dual_eq (x y:PairFock) (H:∀ℓ:PairFock→ₗ[ℂ]ℂ,ℓ x=ℓ y) : x=y := by
  by_contra E
  obtain ⟨ℓ,hℓ⟩:=Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr E)
  exact hℓ (by rw [map_sub,H ℓ,sub_self])

theorem integrated_domain : integratedH*physical=integratedH := by
  apply basis.ext
  intro o
  simp only [Module.End.mul_apply,physical_basis]
  by_cases P:Perturbative.HarmonicCut.physical (basisWord o)
  · have Q:weightExp false o=2 ∧ weightExp true o=2 := (basisWord_physical o).mp P
    rw [if_pos Q]
  · have Q:¬(weightExp false o=2 ∧ weightExp true o=2) := fun q=>P ((basisWord_physical o).mpr q)
    rw [if_neg Q,map_zero,integrated_basis,if_neg P]

theorem integrated_range : physical*integratedH=integratedH := by
  have tar (xs:List Leg) (y:Sites) : physical (target xs y)=target xs y := by
    unfold target
    by_cases Q:Perturbative.HarmonicCut.physical (reassign xs y) <;> simp [Q,physical_actual_word]
  apply basis.ext
  intro o
  simp only [Module.End.mul_apply,integrated_basis]
  by_cases P:Perturbative.HarmonicCut.physical (basisWord o)
  · rw [if_pos P]
    unfold integratedWord
    simp only [map_add,map_sum,map_smul,tar,physical_actual_word,if_pos P]
  · rw [if_neg P,map_zero]

#print axioms actual_integrated_density
#print axioms integrated_domain
#print axioms integrated_range
end AdS5CFT4.SUSY.HarmonicPair
