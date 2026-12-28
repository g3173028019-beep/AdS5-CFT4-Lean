import AdS5CFT4.Protected.TauScalarHodge
import AdS5CFT4.Protected.IIBThreeFormGaugeZero
import AdS5CFT4.Protected.IIBThreeFormHarmonicEigen
/-! The selected null scalar harmonic of every k, including k=0.
Its true eigenvalue and nonzero angular normalization are reused
from the common S5 geometry, while the axiodilaton's physical
10d scalar equation is independent of the G3 mass-shift tower. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauScalar
open Finset Complex Real
open scoped BigOperators
lemma tau_angular{L:ℝ}(hL:0<L)(k:ℕ)(y:Chart):
 d5 (starFieldS L 1 (d5 (yField (selectedY k)))) y univ=
 -(eigenvalue k L:ℂ)*starFieldS L 0 (yField (selectedY k)) y univ:=by
 cases k with
 | zero=>rw [constant_angular];simp [eigenvalue]
 | succ n=>exact original_angular_mode hL n y
lemma angular_nonzero{L:ℝ}(hL:0<L)(k:ℕ):
 starFieldS L 0 (yField (selectedY k)) basepoint univ≠0:=by
 rw [top_star]
 exact mul_ne_zero (by exact_mod_cast (pow_ne_zero 5 (positive_s hL basepoint).ne')) (selected_nonzero k)
lemma scale_C_smooth(L:ℝ)(y:Chart):DifferentiableAt ℝ (fun z=>(sScale L z:ℂ)) y:=by
 simp_rw [scale_den]
 exact ((smooth_den y).inv (den_ne y)).const_mul _
lemma smooth_top(L:ℝ)(k:ℕ)(y:Chart):smoothAt (starFieldS L 0 (yField (selectedY k))) y:=by
 intro J
 simp only [starFieldS,starS,hScale,pow_zero,div_one,yField,Complex.ofReal_pow]
 exact (((scale_C_smooth L y).pow 5).mul_const _).mul (smooth_term _ _ y)
lemma gradient_weight_smooth(L:ℝ)(k:ℕ)(y:Chart)(i:Idx):
 DifferentiableAt ℝ (fun z=>(((sScale L z)^3:ℝ):ℂ)*partDeriv (selectedY k) z i) y:=by
 cases k with
 | zero=>simp [selected_zero,partDeriv]
 | succ n=>exact smooth_weight L n y i
lemma angular_gradient_any{L:ℝ}(hL:0<L)(k:ℕ)(y:Chart)(J:Slot):
 starFieldS L 1 (d5 (yField (selectedY k))) y J=
 (signS Jᶜ:ℂ)*(∑i∈Jᶜ,(-1:ℂ)^before Jᶜ i*
  ((((sScale L y)^3:ℝ):ℂ)*partDeriv (selectedY k) y i)):=by
 unfold starFieldS starS hScale d5 yField
 have H:sScale L y^5/((sScale L y)^2)^1=sScale L y^3:=by field_simp [(positive_s hL y).ne']
 rw [H,mul_sum,mul_sum]
 apply sum_congr rfl;intro i hi;ring
lemma smooth_gradient{L:ℝ}(hL:0<L)(k:ℕ)(y:Chart):smoothAt (starFieldS L 1 (d5 (yField (selectedY k)))) y:=by
 intro J
 simp_rw [angular_gradient_any hL]
 apply DifferentiableAt.const_mul
 exact DifferentiableAt.fun_sum (fun i _=>(gradient_weight_smooth L k y i).const_mul _)
theorem tau_scalar_reduced{L:ℝ}(hL:0<L)(k:ℕ)(phi:Chart→ℂ)(x:Chart)
 (hA:smoothAt (starFieldA L 1 (d5 (scalarForm phi))) x)
 (hB:smoothAt (starFieldA L 0 (scalarForm phi)) x)
 (eqn:d10 (originalStar L phi (selectedY k)) (x,basepoint) univ univ=0):
 d5 (starFieldA L 1 (d5 (scalarForm phi))) x univ=
 (eigenvalue k L:ℂ)*starFieldA L 0 (scalarForm phi) x univ:=by
 rw [actual_scalar_box L phi (selectedY k) (x,basepoint) hA (smooth_top L k _) hB (smooth_gradient hL k _),
   tau_angular hL k] at eqn
 apply mul_right_cancel₀ (angular_nonzero hL k)
 linear_combination eqn
theorem tau_scalar_dimension{L:ℝ}(hL:0<L)(k:ℕ)(d:ℝ)(hd:2≤d)(x:Chart)(hx:0<x 4)
 (hA:smoothAt (starFieldA L 1 (d5 (scalarForm (scalarPower d)))) x)
 (hB:smoothAt (starFieldA L 0 (scalarForm (scalarPower d))) x)
 (eqn:d10 (originalStar L (scalarPower d) (selectedY k)) (x,basepoint) univ univ=0):
 d=(k:ℝ)+4:=by
 have E:=tau_scalar_reduced hL k (scalarPower d) x hA hB eqn
 have F:eigenvalue k L=scalarMass ((k:ℝ)/L) L:=by unfold eigenvalue scalarMass;field_simp [hL.ne'] <;>ring
 rw [F] at E
 have H:=actual_scalar_indicial hL d ((k:ℝ)/L) x hx E
 have M:L^2*scalarMass ((k:ℝ)/L) L=(k:ℝ)*((k:ℝ)+4):=by unfold scalarMass;field_simp [hL.ne'] <;>ring
 rw [M] at H
 have P:(d-(k:ℝ)-4)*(d+(k:ℝ))=0:=by linear_combination H
 rcases mul_eq_zero.mp P with h|h
 · linarith
 · linarith [Nat.cast_nonneg (α:=ℝ) k]
end AdS5CFT4.Protected.KK.ThreeForm.TauScalar
#print axioms AdS5CFT4.Protected.KK.ThreeForm.TauScalar.tau_scalar_reduced
#print axioms AdS5CFT4.Protected.KK.ThreeForm.TauScalar.tau_scalar_dimension
