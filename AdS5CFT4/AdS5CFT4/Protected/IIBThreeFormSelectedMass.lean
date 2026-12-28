import AdS5CFT4.Protected.IIBThreeFormHarmonicEigen
import AdS5CFT4.Protected.IIBThreeFormRadial
/-! Join the independently evaluated nonzero angular harmonic to the
actual original IIB equation. Unlike the earlier general reduction,
the angular eigenvalue is no longer a hypothesis for this complete
selected nonzero [0,k,0] family. The 10d dynamics and regularity of
external B remain explicit inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open scoped BigOperators
lemma smooth_selected_top(L:ℝ)(n:ℕ)(x:Chart):
 smoothAt (starFieldS L 0 (yField (selectedY (n+1)))) x:=by
 intro J
 have E:(fun y=>starFieldS L 0 (yField (selectedY (n+1))) y J)=
   fun y=>((2*(L:ℂ))^5*(denominator y)⁻¹^5)*(signS Jᶜ:ℂ)*selectedY (n+1) y:=by
   funext y
   unfold starFieldS starS hScale yField
   rw [pow_zero,div_one]
   push_cast;rw [scale_den];ring
 rw [E]
 exact (((smooth_inv 5 x).const_mul _).mul_const _).mul (smooth_term _ _ x)
lemma smooth_selected_grad{L:ℝ}(hL:0<L)(n:ℕ)(x:Chart):
 smoothAt (starFieldS L 1 (d5 (yField (selectedY (n+1))))) x:=by
 intro J
 have E:(fun y=>starFieldS L 1 (d5 (yField (selectedY (n+1)))) y J)=
   fun y=>∑i∈Jᶜ,(signS Jᶜ:ℂ)*(-1:ℂ)^before Jᶜ i*
      ((((sScale L y)^3:ℝ):ℂ)*partDeriv (selectedY (n+1)) y i):=by
   funext y
   unfold starFieldS starS hScale d5 yField
   have H:sScale L y^5/(sScale L y^2)^1=sScale L y^3:=by field_simp [(positive_s hL y).ne']
   rw [H,mul_sum]
   apply sum_congr rfl;intro i hi;ring
 rw [E]
 exact DifferentiableAt.fun_sum (fun i _=>(smooth_weight L n x i).const_mul _)
theorem explicit_KK_mass{L:ℝ}(hL:0<L)(n:ℕ)(B:Field)(x:Chart)(hx:0<x 4)
 (hAB:smoothAt (starFieldA L 3 (d5 B)) x)
 (hBB:smoothAt (starFieldA L 2 B) x)
 (eom:∀I:Slot,I.card=3→d10 (starG L B (selectedY (n+1))) (x,basepoint) I univ=
 Complex.I*rrMagneticWedge L B (selectedY (n+1)) (x,basepoint) I)
 (I:Slot)(hi:I.card=2):
 massOp L (massOp L B) x I-(4/L:ℝ)*massOp L B x I-(eigenvalue (n+1) L:ℂ)*B x I=0:=by
 apply mass_polynomial hL B x hx _ hAB _ I hi
 intro J hj
 exact reduced_equation L B (selectedY (n+1)) (x,basepoint) _ hAB (smooth_selected_top L n _) hBB
   (smooth_selected_grad hL n _) (original_angular_mode hL n _) (by
     rw [top_star];exact mul_ne_zero (by exact_mod_cast (pow_ne_zero 5 (positive_s hL basepoint).ne')) (selected_nonzero _)) J hj (eom J hj)
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.explicit_KK_mass
