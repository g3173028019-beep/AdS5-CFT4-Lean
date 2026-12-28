import AdS5CFT4.SUSY.HarmonicPairWordCenter
import AdS5CFT4.Perturbative.HarmonicFullAction
/-! The existing signed migration coefficients of the actual
massless two-particle angular cut are the literal summands of
the projected physical Fock rotation. No duplicate beta sums. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical
open AdS5CFT4.Perturbative.HarmonicCut
open scoped Interval

theorem physical_word_angular (θ : ℝ) (xs : List Leg)
    (h : Perturbative.HarmonicCut.physical xs) :
    angular θ (wordVal xs) =
      wordVal xs - ((choices xs.length).map (fun y=>coef θ xs y •
        (if Perturbative.HarmonicCut.physical (reassign xs y) then wordVal (reassign xs y) else 0))).sum := by
  change HarmonicPair.physical ((1-T θ) (HarmonicPair.physical (wordVal xs))) = _
  rw [physical_actual_word,if_pos h,LinearMap.sub_apply,Module.End.one_apply,
    map_sub,physical_actual_word,if_pos h,actual_word_rotation,map_list_sum]
  congr 1
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  simp [Function.comp_def,map_smul,physical_actual_word]

/-- The actual off-diagonal migration scalar readout for a physical
input/output is the old independently integrated angular coefficient,
with the correct minus sign from the forward subtraction. -/
theorem measured_word_migration (xs : List Leg) (y : Sites)
    (h : xs.length=y.length) (P : Perturbative.HarmonicCut.physical xs)
    (Q : Perturbative.HarmonicCut.physical (reassign xs y)) (M : moves xs y ≠ 0) :
    ∃ p q : ℕ, moves xs y=2*(p+1) ∧ stay xs y=2*q ∧
      (∀ θ : ℝ, -(coef θ xs y)=
        (-((-1:ℂ)^leftMoves xs y))* (Real.sin θ:ℂ)^(2*(p+1))*(Real.cos θ:ℂ)^(2*q)) ∧
      angularCoeff (leftMoves xs y) (rightMoves xs y) (stay xs y)=
        -((-1:ℝ)^leftMoves xs y)*(∫θ:ℝ in (0:ℝ)..Real.pi/2,
        2*(Real.cos θ/Real.sin θ)*Real.sin θ^(2*(p+1))*Real.cos θ^(2*q)) := by
  obtain ⟨p,q,L,S,A⟩ := measured_off xs y h P Q M
  refine ⟨p,q,L,S,?_,A⟩
  intro θ
  rw [marked_word,show leftMoves xs y+rightMoves xs y=2*(p+1) from L,S]
  ring

#print axioms physical_word_angular
#print axioms measured_word_migration
end AdS5CFT4.SUSY.HarmonicPair
