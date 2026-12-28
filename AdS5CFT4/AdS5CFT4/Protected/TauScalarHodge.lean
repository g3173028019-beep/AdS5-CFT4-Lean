import AdS5CFT4.Protected.IIBInternalScalarRadial
/-! Actual ten-dimensional scalar Laplace density in the same
AdS5×S5 chart as the established G3 reductions. The separate
external/internal scalar field is differentiated before applying
the original diagonal metric Hodge. No scalar KK mass inserted. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauScalar
open Finset Complex
open scoped BigOperators
def splitD(phi Y:Chart→ℂ):Field10:=fun x I J=>
 productField 1 0 (d5 (scalarForm phi)) (yField Y) x I J+
 productField 0 1 (scalarForm phi) (d5 (yField Y)) x I J
theorem original_scalar_d(phi Y:Chart→ℂ)(x:ProductChart)(I J:Slot)
 (hφ:DifferentiableAt ℝ phi x.1)(hY:DifferentiableAt ℝ Y x.2):
 d10 (productField 0 0 (scalarForm phi) (yField Y)) x I J=splitD phi Y x I J:=by
 have A:smoothAt (scalarForm phi) x.1:=by intro I;exact hφ
 have B:smoothAt (yField Y) x.2:=by intro J;exact hY
 by_cases P:I.card=1∧J.card=0
 · rw [derivative_A 0 0 _ _ _ _ _ P.1 P.2 A B]
   unfold splitD productField
   rw [if_pos P,if_neg (show ¬(I.card=0∧J.card=1) by omega),add_zero]
 by_cases Q:I.card=0∧J.card=1
 · rw [derivative_S 0 0 _ _ _ _ _ Q.1 Q.2 A B]
   unfold splitD productField
   rw [if_neg P,if_pos Q];ring
 rw [derivative_other 0 0 _ _ _ _ _ ⟨P,Q⟩]
 unfold splitD productField;simp only [if_neg P,if_neg Q,zero_add]
lemma sign_10:∀I J:Slot,I.card=1→J.card=0→sign10 (join I J)=signA I*signS J:=by decide
lemma sign_01:∀I J:Slot,I.card=0→J.card=1→sign10 (join I J)= -(signA I*signS J):=by decide
def originalStar(L:ℝ)(phi Y:Chart→ℂ):Field10:=fun x I J=>
 if I.card=4∧J.card=5 then rawStar (aScale L x.1) (sScale L x.2) 1 0 (d5 (scalarForm phi) x.1) (yField Y x.2) I J
 else if I.card=5∧J.card=4 then rawStar (aScale L x.1) (sScale L x.2) 0 1 (scalarForm phi x.1) (d5 (yField Y) x.2) I J
 else 0
def splitStar(L:ℝ)(phi Y:Chart→ℂ):Field10:=fun x I J=>
 productField 4 5 (starFieldA L 1 (d5 (scalarForm phi))) (starFieldS L 0 (yField Y)) x I J-
 productField 5 4 (starFieldA L 0 (scalarForm phi)) (starFieldS L 1 (d5 (yField Y))) x I J
theorem actual_star(L:ℝ)(phi Y:Chart→ℂ)(x:ProductChart)(I J:Slot):
 originalStar L phi Y x I J=splitStar L phi Y x I J:=by
 have H(p q:ℕ):aScale L x.1^5*sScale L x.2^5/(((aScale L x.1)^2)^p*((sScale L x.2)^2)^q)=hScale (aScale L x.1) p*hScale (sScale L x.2) q:=by unfold hScale;ring
 by_cases P:I.card=4∧J.card=5
 · unfold originalStar splitStar productField
   have E:¬(I.card=5∧J.card=4):=by omega
   simp only [if_pos P,if_neg E,sub_zero]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_10 Iᶜ Jᶜ (by simp [card_compl,P.1]) (by simp [card_compl,P.2])]
   push_cast;ring
 by_cases Q:I.card=5∧J.card=4
 · unfold originalStar splitStar productField
   simp only [if_neg P,if_pos Q,zero_sub]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_01 Iᶜ Jᶜ (by simp [card_compl,Q.1]) (by simp [card_compl,Q.2])]
   push_cast;ring
 simp [originalStar,splitStar,productField,P,Q]
/-- d* d of the original scalar field on the full ten-frame,
not two ad hoc radial equations. -/
theorem actual_scalar_box(L:ℝ)(phi Y:Chart→ℂ)(x:ProductChart)
 (hA:smoothAt (starFieldA L 1 (d5 (scalarForm phi))) x.1)
 (hS:smoothAt (starFieldS L 0 (yField Y)) x.2)
 (hB:smoothAt (starFieldA L 0 (scalarForm phi)) x.1)
 (hD:smoothAt (starFieldS L 1 (d5 (yField Y))) x.2):
 d10 (originalStar L phi Y) x univ univ=
 d5 (starFieldA L 1 (d5 (scalarForm phi))) x.1 univ*starFieldS L 0 (yField Y) x.2 univ+
 starFieldA L 0 (scalarForm phi) x.1 univ*d5 (starFieldS L 1 (d5 (yField Y))) x.2 univ:=by
 have E:originalStar L phi Y=splitStar L phi Y:=by funext x I J;exact actual_star L phi Y x I J
 rw [E];unfold splitStar
 rw [d10_sub _ _ _ _ _ (smooth_product 4 5 _ _ x hA hS) (smooth_product 5 4 _ _ x hB hD),
   derivative_A 4 5 _ _ _ _ _ (by decide) (by decide) hA hS,
   derivative_S 5 4 _ _ _ _ _ (by decide) (by decide) hB hD]
 norm_num
end AdS5CFT4.Protected.KK.ThreeForm.TauScalar
#print axioms AdS5CFT4.Protected.KK.ThreeForm.TauScalar.original_scalar_d
#print axioms AdS5CFT4.Protected.KK.ThreeForm.TauScalar.actual_scalar_box
