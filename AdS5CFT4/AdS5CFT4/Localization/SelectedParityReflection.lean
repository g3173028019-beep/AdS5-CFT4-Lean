import AdS5CFT4.Localization.SelectedHermiteKernel
import AdS5CFT4.Localization.OrientifoldHermiteParity
import AdS5CFT4.Localization.OrientifoldWilson
/-! Actual even/odd filling symmetry separates the long and short
B/C/D root families. A reflection of one Gaussian coordinate is
measure preserving. Because every occupied Hermite has the same
parity, it identifies the actual weighted x+y and x−y pair laws.
No equality of individual original eigenvalues is asserted. -/
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open OrientifoldHermiteParity OrientifoldWilson
lemma hermite_reflect(e n:ℕ)(E:e≤1)(x:ℝ):
    (hermiteR (2*n+e)).eval (-x)=(-1:ℝ)^e*(hermiteR (2*n+e)).eval x:=by
  rw [hermite_reassembled e n E,hermite_reassembled e n E,neg_sq,neg_pow]
  ring
lemma chosen_orb_reflect(e N:ℕ)(E:e≤1)(a b:Fin N)(x:ℝ):
    orb (chosen e N) a b (-x)=orb (chosen e N) a b x:=by
  simp only [orb_read,chosen,occupation,hermite_reflect e _ E]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp E with rfl|rfl <;>simp
lemma chosen_term_reflect(e N:ℕ)(E:e≤1)(a:Fin N)(x y:ℝ):
    term (chosen e N) a x (-y)=(-1:ℝ)^e*term (chosen e N) a x y:=by
  unfold term chosen occupation
  rw [hermite_reflect e _ E]
  ring
lemma chosen_kernel_diag_reflect(e N:ℕ)(E:e≤1)(x:ℝ):
    kernel (chosen e N) (-x) (-x)=kernel (chosen e N) x x:=by
  unfold kernel
  simp only [term_diag,chosen_orb_reflect e N E]
lemma chosen_kernel_reflect(e N:ℕ)(E:e≤1)(x y:ℝ):
    kernel (chosen e N) x (-y)=(-1:ℝ)^e*kernel (chosen e N) x y:=by
  unfold kernel
  simp_rw [chosen_term_reflect e N E,←mul_sum]
lemma chosen_pair_reflect(e N:ℕ)(E:e≤1)(x y:ℝ):
    pair (chosen e N) x (-y)=pair (chosen e N) x y:=by
  unfold pair
  rw [chosen_kernel_diag_reflect e N E,chosen_kernel_reflect e N E]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp E with rfl|rfl <;>simp
def reflect (p:ℝ×ℝ):ℝ×ℝ:=(p.1,-p.2)
lemma reflect_meas:Measurable reflect:=by unfold reflect;fun_prop
lemma reflect_law:(stdGaussian.prod stdGaussian).map reflect=stdGaussian.prod stdGaussian:=by
  change Measure.map (Prod.map id (fun x:ℝ↦ -x)) (stdGaussian.prod stdGaussian)=_
  rw [←Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,gaussianReal_map_neg,neg_zero]
lemma plus_admissible(e N:ℕ)(E:e≤1)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0≤C)
    (D:∀z,|g z|≤C*(1+z^2)):admissible (chosen e N) (fun p↦g (p.1+p.2)):=by
  intro a b c d
  let f:=fun p:ℝ×ℝ↦g (p.1-p.2)*orb (chosen e N) a b p.1*orb (chosen e N) c d p.2
  have I:Integrable f (stdGaussian.prod stdGaussian):=gap_admissible (chosen e N) g M C0 D a b c d
  have J:Integrable f ((stdGaussian.prod stdGaussian).map reflect):=by rw [reflect_law];exact I
  have K:Integrable (f ∘ reflect) (stdGaussian.prod stdGaussian):=
    (integrable_map_measure J.aestronglyMeasurable reflect_meas.aemeasurable).mp J
  apply K.congr
  exact Filter.Eventually.of_forall (fun p↦by
    simp [f,reflect,Function.comp_def,chosen_orb_reflect e N E])
theorem plus_minus_actual(e n:ℕ)(E:e≤1)(g:ℝ→ℝ)(M:Measurable g){C:ℝ}(C0:0≤C)
    (D:∀z,|g z|≤C*(1+z^2)):
    observed n (chosen e (n+2)) (fun p↦g (p.1+p.2))=
      observed n (chosen e (n+2)) (fun p↦g (p.1-p.2)):=by
  rw [observed_kernel n _ (chosen_injective _ _) _ (plus_admissible e _ E g M C0 D),
    observed_kernel n _ (chosen_injective _ _) _ (gap_admissible _ g M C0 D)]
  let f:=fun p:ℝ×ℝ↦g (p.1-p.2)*pair (chosen e (n+2)) p.1 p.2
  have I:Integrable f (stdGaussian.prod stdGaussian):=
    pair_product_integrable _ _ (gap_admissible _ g M C0 D)
  have J:AEStronglyMeasurable f ((stdGaussian.prod stdGaussian).map reflect):=by rw [reflect_law];exact I.aestronglyMeasurable
  have H:=integral_map reflect_meas.aemeasurable J
  rw [reflect_law] at H
  change (∫p:ℝ×ℝ,g (p.1+p.2)*pair (chosen e (n+2)) p.1 p.2 ∂stdGaussian.prod stdGaussian)=
      ∫p:ℝ×ℝ,f p ∂stdGaussian.prod stdGaussian
  rw [H]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p↦by simp [f,reflect,chosen_pair_reflect e _ E])
#print axioms plus_minus_actual
end AdS5CFT4.Localization.SelectedJoint
