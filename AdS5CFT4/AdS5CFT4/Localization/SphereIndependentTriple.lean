import AdS5CFT4.Localization.SphereThreeGaussian
/-! # Actual independent-colour connected triple selection
No equality of non-Abelian traces or large-N projection is
assumed. On the true D-fold independent Gaussian probability
space, the product of three mean-zero scalar colour functions
is integrable and averages to zero unless all three labels
coincide, provided the within-colour pair/triple products are
integrable. The proof uses the actual finite product measure.
-/
open MeasureTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereIndependentTriple
open SphereThreeGaussian (State measure)
abbrev Colors(D:ℕ):Type:=Fin D→State
abbrev colorMeasure(D:ℕ):Measure (Colors D):=Measure.pi (fun _ ↦measure)
variable {D:ℕ}
def mark(i k:Fin D)(f:State→ℂ)(p:State):ℂ:=if k=i then f p else 1
def slot(i j k l:Fin D)(f g h:State→ℂ)(p:State):ℂ:=
  mark i l f p*mark j l g p*mark k l h p

theorem one_mark(i:Fin D)(f:State→ℂ)(p:Colors D):
    (∏l,mark i l f (p l))=f (p i):=by
  rw [prod_eq_single i]
  · simp [mark]
  · intro j _ H;simp [mark,H]
  · simp

theorem actual_product(i j k:Fin D)(f g h:State→ℂ)(p:Colors D):
    f (p i)*g (p j)*h (p k)=∏l,slot i j k l f g h (p l):=by
  unfold slot
  rw [prod_mul_distrib,prod_mul_distrib,one_mark,one_mark,one_mark]

theorem slot_integrable(i j k l:Fin D){f g h:State→ℂ}
    (F:Integrable f measure)(G:Integrable g measure)(H:Integrable h measure)
    (FG:Integrable (fun p ↦f p*g p) measure)(FH:Integrable (fun p ↦f p*h p) measure)
    (GH:Integrable (fun p ↦g p*h p) measure)(FGH:Integrable (fun p ↦f p*g p*h p) measure):
    Integrable (slot i j k l f g h) measure:=by
  unfold slot mark
  split_ifs <;> (try simp only [one_mul,mul_one])
  all_goals first | exact F | exact G | exact H | exact FG | exact FH | exact GH | exact FGH | exact integrable_const _

theorem product_i(i j k:Fin D){f g h:State→ℂ}
    (F:Integrable f measure)(G:Integrable g measure)(H:Integrable h measure)
    (FG:Integrable (fun p ↦f p*g p) measure)(FH:Integrable (fun p ↦f p*h p) measure)
    (GH:Integrable (fun p ↦g p*h p) measure)(FGH:Integrable (fun p ↦f p*g p*h p) measure):
    Integrable (fun p:Colors D ↦f (p i)*g (p j)*h (p k)) (colorMeasure D):=by
  simp_rw [actual_product]
  exact Integrable.fintype_prod (fun l ↦slot_integrable i j k l F G H FG FH GH FGH)

theorem slot_first(i j k:Fin D)(IJ:i≠j)(IK:i≠k)(f g h:State→ℂ):
    slot i j k i f g h=f:=by
  funext p
  simp [slot,mark,IJ,IK]
theorem slot_second(i j k:Fin D)(JI:j≠i)(JK:j≠k)(f g h:State→ℂ):
    slot i j k j f g h=g:=by
  funext p
  simp [slot,mark,JI,JK]
theorem slot_third(i j k:Fin D)(KI:k≠i)(KJ:k≠j)(f g h:State→ℂ):
    slot i j k k f g h=h:=by
  funext p
  simp [slot,mark,KI,KJ]

theorem separated(i j k:Fin D)(f g h:State→ℂ)
    (F:(∫p,f p ∂measure)=0)(G:(∫p,g p ∂measure)=0)(H:(∫p,h p ∂measure)=0)
    (S:¬(i=j ∧ j=k)):
    (∫p:Colors D,f (p i)*g (p j)*h (p k) ∂colorMeasure D)=0:=by
  simp_rw [actual_product,integral_fintype_prod_eq_prod]
  by_cases A:i=j
  · have B:j≠k:=fun Q ↦S ⟨A,Q⟩
    have C:k≠i:=fun Q ↦B (A.symm.trans Q.symm)
    apply Finset.prod_eq_zero (mem_univ k)
    rw [slot_third i j k C B.symm,H]
  · by_cases B:i=k
    · have C:j≠k:=fun Q ↦A (B.trans Q.symm)
      apply Finset.prod_eq_zero (mem_univ j)
      rw [slot_second i j k (Ne.symm A) C,G]
    · apply Finset.prod_eq_zero (mem_univ i)
      rw [slot_first i j k A B,F]

theorem same(i:Fin D)(f g h:State→ℂ)
    (H:Integrable (fun p ↦f p*g p*h p) measure):
    (∫p:Colors D,f (p i)*g (p i)*h (p i) ∂colorMeasure D)=∫p:State,f p*g p*h p ∂measure:=
  integral_comp_eval (μ:=fun _:Fin D ↦measure) (i:=i) (f:=fun p ↦f p*g p*h p) H.aestronglyMeasurable

#print axioms product_i
#print axioms separated
end AdS5CFT4.Localization.SphereIndependentTriple
