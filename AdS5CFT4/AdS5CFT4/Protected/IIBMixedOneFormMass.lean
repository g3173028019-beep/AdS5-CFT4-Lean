import AdS5CFT4.Protected.IIBMixedKillingSupport
import AdS5CFT4.Protected.IIBMixedOneFormProduct
/-! The selected mixed G3 vector with the true S5 coexact Killing
mode. The independently supplied linearized IIB equation is d*G =
iF5∧G, whose RR term is identically zero for these bidegrees.
Together with the actual angular mode and separated Hodge rows
this yields the massive Proca equation, not the metric/F5 vector. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Complex
open scoped BigOperators
theorem mixed_proca{L:ℝ}(hL:0<L)(A:Field)(x:Chart)
 (hDA:smoothAt (starFieldA L 2 (d5 A)) x)
 (hAS:smoothAt (starFieldA L 1 A) x)
 (eom:∀y I J,d10 (originalStar L A omega) (x,y) I J=0):
 (∀I:Slot,I.card=4→d5 (starFieldA L 2 (d5 A)) x I+
   (8/(L:ℂ)^2)*starFieldA L 1 A x I=0) ∧
 d5 (starFieldA L 1 A) x univ=0:=by
 constructor
 · intro I hi
   let y:Chart:=basis 0
   let J:Slot:=univ.erase 1
   have hj:J.card=4:=by decide
   have H:=(derivative_star_rows L A omega (x,y) I J hDA (smooth_angular_one hL y) hAS (smooth_angular_two hL y)).1 hi hj
   rw [eom,angular_mass hL y J hj] at H
   apply (mul_eq_zero.mp (show (d5 (starFieldA L 2 (d5 A)) x I+
       (8/(L:ℂ)^2)*starFieldA L 1 A x I)*starFieldS L 1 omega y J=0 by linear_combination H)).resolve_right
   exact angular_point_one hL
 · let y:Chart:=0
   let J:Slot:=(univ.erase 1).erase 0
   have hj:J.card=3:=by decide
   have H:=(derivative_star_rows L A omega (x,y) univ J hDA (smooth_angular_one hL y) hAS (smooth_angular_two hL y)).2.2 (by decide) hj
   rw [eom] at H
   exact (mul_eq_zero.mp (show d5 (starFieldA L 1 A) x univ*
       starFieldS L 2 (d5 omega) y J=0 by linear_combination H)).resolve_right (angular_point_two hL)
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.mixed_proca
