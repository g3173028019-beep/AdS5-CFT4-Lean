import AdS5CFT4.Protected.IIBMixedChargedHodge
import AdS5CFT4.Protected.IIBMixedVectorRadial
/-! Complete selected charged coexact vector mass/dimension branch.
The actual ten-dimensional differential/Hodge rows are shared from
the uncharged mode, with new independently verified angular input
and nonzero representatives at every degree. No claim of complete
KK multiplicities or interacting SYM operators. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged
open Finset Real Complex
open scoped BigOperators
theorem charged_proca{L:ℝ}(hL:0<L)(n:ℕ)(A:Field)(x:Chart)
 (hDA:smoothAt (starFieldA L 2 (d5 A)) x)
 (hAS:smoothAt (starFieldA L 1 A) x)
 (eom:∀y I J,d10 (originalStar L A (chargedOmega n)) (x,y) I J=0):
 (∀I:Slot,I.card=4→d5 (starFieldA L 2 (d5 A)) x I+
   chargedMass L n*starFieldA L 1 A x I=0) ∧
 d5 (starFieldA L 1 A) x univ=0:=by
 constructor
 · intro I hi
   let J:Slot:=univ.erase 3
   have hj:J.card=4:=by decide
   have H:=(derivative_star_rows L A (chargedOmega n) (x,testPoint) I J hDA
      (smooth_one hL n testPoint) hAS (smooth_two hL n testPoint)).1 hi hj
   rw [eom,angular_mass hL n testPoint J hj] at H
   apply (mul_eq_zero.mp (show (d5 (starFieldA L 2 (d5 A)) x I+
       chargedMass L n*starFieldA L 1 A x I)*starFieldS L 1 (chargedOmega n) testPoint J=0 by linear_combination H)).resolve_right
   exact nonzero_one hL n
 · let y:Chart:=basis 0
   let J:Slot:=(univ.erase 3).erase 2
   have hj:J.card=3:=by decide
   have H:=(derivative_star_rows L A (chargedOmega n) (x,y) univ J hDA
      (smooth_one hL n y) hAS (smooth_two hL n y)).2.2 (by decide) hj
   rw [eom] at H
   exact (mul_eq_zero.mp (show d5 (starFieldA L 1 A) x univ*
       starFieldS L 2 (d5 (chargedOmega n)) y J=0 by linear_combination H)).resolve_right (nonzero_two hL n)
/-- General radial Proca law, with the actual original d* d and
mass slot already established independently of the angular choice. -/
theorem radial_proca_polynomial{L:ℝ}(hL:0<L)(M d:ℝ)(x:Chart)(hx:0<x 4)
 (e:d5 (starFieldA L 2 (d5 (radialA d))) x (univ.erase 1)+
   ((M:ℂ)/(L:ℂ)^2)*starFieldA L 1 (radialA d) x (univ.erase 1)=0):
 d*(d-2)=M:=by
 rw [actual_external_density L d x hx,actual_mass_slot] at e
 unfold scalarPower at e
 have H:(x 4)^d=(x 4)^(d-3)*(x 4)^3:=by
   rw [←Real.rpow_natCast,←Real.rpow_add hx];congr 1 <;>norm_num <;>ring
 rw [H] at e
 have B:(L/x 4)^3*((x 4)^(d-3)*(x 4)^3)=L^3*(x 4)^(d-3):=by field_simp [hx.ne'] <;>ring
 have A:(L*d*(d-2)*(x 4)^(d-3))-(M/L^2)*((L/x 4)^3*((x 4)^(d-3)*(x 4)^3))=0:=by
   have C:(L*d*(d-2)*(x 4)^(d-3))+(M/L^2)*(-((L/x 4)^3)*((x 4)^(d-3)*(x 4)^3))=0:=by exact_mod_cast e
   linear_combination C
 rw [B] at A
 have F:(M/L^2)*(L^3*(x 4)^(d-3))=M*L*(x 4)^(d-3):=by field_simp [hL.ne'] <;>ring
 rw [F] at A
 have E:L*(x 4)^(d-3)≠0:=mul_ne_zero hL.ne' (rpow_pos_of_pos hx _).ne'
 apply mul_right_cancel₀ E
 linear_combination A
/-- Extra positive null-power q=n+1; selected standard dimension
Δ=q+5, while the independent uncharged case gave Δ=5. -/
theorem charged_dimension{L:ℝ}(hL:0<L)(n:ℕ)(d:ℝ)(hd:1≤d)(x:Chart)(hx:0<x 4)
 (hDA:smoothAt (starFieldA L 2 (d5 (radialA d))) x)
 (hAS:smoothAt (starFieldA L 1 (radialA d)) x)
 (eom:∀y I J,d10 (originalStar L (radialA d) (chargedOmega n)) (x,y) I J=0):
 d+1=(n:ℝ)+6:=by
 have E:=(charged_proca hL n (radialA d) x hDA hAS eom).1 (univ.erase 1) (by decide)
 unfold chargedMass at E
 have F:((n:ℂ)+3)*((n:ℂ)+5)=((((n:ℝ)+3)*((n:ℝ)+5):ℝ):ℂ):=by push_cast;rfl
 rw [F] at E
 have G:=radial_proca_polynomial hL (((n:ℝ)+3)*((n:ℝ)+5)) d x hx E
 have H:(d-((n:ℝ)+5))*(d+((n:ℝ)+3))=0:=by linear_combination G
 rcases mul_eq_zero.mp H with h|h
 · linarith
 · linarith [Nat.cast_nonneg (α:=ℝ) n]
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.charged_proca
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.Charged.charged_dimension
