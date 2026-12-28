import AdS5CFT4.Protected.CompactBFAction

/-! Local compact fields obey the projected real equations with the
same absolute coefficients as the separately normalized quadratic action.
All exterior/Hodge derivatives are genuine real Frechet derivatives.
The ten-dimensional linearized equations remain physical inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Finset Complex Real
open scoped BigOperators
lemma compact_field_read(t gs:ℝ)(b c:RealField)(x:Chart):compactPair t gs b c x=compactCoeff t gs (b x) (c x):=by
 funext I;apply Complex.ext <;>simp [compactPair,compactCoeff]
lemma actual_compact_curl(t gs:ℝ)(b c:RealField)(x:Chart)
 (h:smoothAt (compactPair t gs b c) x)
 (hb:∀y I,DifferentiableAt ℝ (fun y=>b y I) y)
 (hc:∀y I,DifferentiableAt ℝ (fun y=>c y I) y):
 d5 (compactPair t gs b c) x=compactCoeff t gs (dR b x) (dR c x):=by
 funext I;apply Complex.ext
 · rw [actual_d_re _ _ _ h,actual_compact_re,real_d_scale t b hb,compactCoeff_re];rfl
 · rw [actual_d_im _ _ _ h,actual_compact_im,real_d_scale (t*gs) c hc,compactCoeff_im];rfl

theorem actual_physical_density{L:ℝ}(hL:0<L)(G10 α gs:ℝ)(b c:RealField)(x:Chart)(hx:0<x 4)
 (h:smoothAt (compactPair (β α) gs b c) x)
 (hb:∀y I,DifferentiableAt ℝ (fun y=>b y I) y)
 (hc:∀y I,DifferentiableAt ℝ (fun y=>c y I) y):
 η L G10*(Action.quadratic (aScale L x) (4/L) 0 (compactPair (β α) gs b c x) (massOp L (compactPair (β α) gs b c) x)).re=
 -(aB L G10 α/2)*realPair (aScale L x) 3 (dR b x) (dR b x)-
 (aC L G10 α gs/2)*realPair (aScale L x) 3 (dR c x) (dR c x)+
 level L G10 α gs/2*(realWedge (c x) (dR b x)-realWedge (b x) (dR c x)):=by
 change η L G10*(Action.quadratic (aScale L x) (4/L) 0 (compactPair (β α) gs b c x)
   (Action.Istar (aScale L x) (d5 (compactPair (β α) gs b c) x))).re=_
 rw [compact_field_read,actual_compact_curl _ _ _ _ _ h hb hc]
 exact actual_compact_density (positive_a hL hx).ne' L G10 α gs _ _ _ _

lemma compact_EOM_project{L α gs:ℝ}(hα:0<α)(hg:0<gs)(b c:RealField)(x:Chart)(I:Slot)
 (h:∀y,smoothAt (compactPair (β α) gs b c) y)
 (hAB:smoothAt (starFieldA L 3 (d5 (compactPair (β α) gs b c))) x)
 (hb:∀y J,DifferentiableAt ℝ (fun y=>b y J) y)
 (hc:∀y J,DifferentiableAt ℝ (fun y=>c y J) y)
 (hSb:∀y J,DifferentiableAt ℝ (fun y=>starR L 3 (dR b) y J) y)
 (hSc:∀y J,DifferentiableAt ℝ (fun y=>starR L 3 (dR c) y J) y)
 (E:d5 (starFieldA L 3 (d5 (compactPair (β α) gs b c))) x I=
   -(Complex.I*(4/L:ℝ))*d5 (compactPair (β α) gs b c) x I):
 dR (starR L 3 (dR b)) x I=(4/L)*gs*dR c x I ∧
 gs*dR (starR L 3 (dR c)) x I= -(4/L)*dR b x I:=by
 obtain ⟨R,J⟩:=actual_projected_equations L (compactPair (β α) gs b c) x I h hAB E
 rw [actual_compact_re,actual_compact_im,real_d_scale _ b hb,real_d_scale _ c hc,real_star_scale,real_d_scale _ _ hSb] at R
 rw [actual_compact_re,actual_compact_im,real_d_scale _ b hb,real_d_scale _ c hc,real_star_scale,real_d_scale _ _ hSc] at J
 unfold rscale at R J
 have T:β α≠0:=by unfold β;positivity
 constructor
 · apply mul_left_cancel₀ T;linear_combination R
 · apply mul_left_cancel₀ T;linear_combination J

theorem actual_compact_EOM{L α gs:ℝ}(hL:0<L)(hα:0<α)(hg:0<gs)(G10:ℝ)(b c:RealField)(x:Chart)(I:Slot)(hI:I.card=3)
 (h:∀y,smoothAt (compactPair (β α) gs b c) y)
 (hAB:smoothAt (starFieldA L 3 (d5 (compactPair (β α) gs b c))) x)
 (hBB:smoothAt (starFieldA L 2 (compactPair (β α) gs b c)) x)
 (hb:∀y J,DifferentiableAt ℝ (fun y=>b y J) y)
 (hc:∀y J,DifferentiableAt ℝ (fun y=>c y J) y)
 (hSb:∀y J,DifferentiableAt ℝ (fun y=>starR L 3 (dR b) y J) y)
 (hSc:∀y J,DifferentiableAt ℝ (fun y=>starR L 3 (dR c) y J) y)
 (equation:d10 (starG L (compactPair (β α) gs b c) (selectedY 0)) (x,basepoint) I univ=
   Complex.I*rrMagneticWedge L (compactPair (β α) gs b c) (selectedY 0) (x,basepoint) I):
 aB L G10 α*dR (starR L 3 (dR b)) x I=level L G10 α gs*dR c x I ∧
 aC L G10 α gs*dR (starR L 3 (dR c)) x I= -(level L G10 α gs)*dR b x I:=by
 have E:=actual_ten_zero_reduced hL _ x hAB hBB I hI equation
 obtain ⟨R,J⟩:=compact_EOM_project hα hg b c x I h hAB hb hc hSb hSc E
 unfold aC level
 constructor
 · linear_combination (aB L G10 α)*R
 · linear_combination (aB L G10 α*gs)*J
#print axioms actual_physical_density
#print axioms actual_compact_EOM
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
