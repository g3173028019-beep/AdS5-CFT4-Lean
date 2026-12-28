import AdS5CFT4.Protected.TauG3AngularCharge
import AdS5CFT4.Protected.TauG3BilinearMass

/-! Measured S5 reduction of the two actual tensor bidegree pairs.
The external volume density is already in bilinear; the spherical
unit measure and its genuine tangent-gradient norm are integrated
here. The physical sphere measure contributes L⁵ and its gradient
inverse metric L⁻². Opposite angular charges are independent
charged IIB fields, not conjugation of the external tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Complex Finset MeasureTheory InternalTwo
open scoped Classical ComplexConjugate

def sameScalar(k:ℕ)(s:RoundFive.S):ℂ:=selectedGlobal k s*selectedGlobal k s
def oppScalar(k:ℕ)(s:RoundFive.S):ℂ:=selectedGlobal k s*conj (selectedGlobal k s)
def sameGrad(k:ℕ)(s:RoundFive.S):ℂ:=∑i:Axis,(tangentGradient k s i)^2
def oppGrad(k:ℕ)(s:RoundFive.S):ℂ:=∑i:Axis,tangentGradient k s i*conj (tangentGradient k s i)

lemma oppScalar_int(k:ℕ):Integrable (oppScalar k) RoundFive.angular:=by
 apply (selected_integrable k).ofReal.congr
 filter_upwards with s
 unfold oppScalar
 rw [mul_comm,←normSq_eq_conj_mul_self] <;> rfl

lemma sameScalar_int(k:ℕ):Integrable (sameScalar k) RoundFive.angular:=by
 letI:CompactSpace RoundFive.S:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:RoundFive.T) 1)
 have H:Continuous (sameScalar k):=by unfold sameScalar selectedGlobal RoundFive.harmonic RoundFive.scalar RoundFive.real6;fun_prop
 exact H.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sameGrad_int(n:ℕ):Integrable (sameGrad (n+1)) RoundFive.angular:=by
 apply ((sameScalar_int (n+1)).const_mul (-((n:ℂ)+1)^2)).congr
 filter_upwards with s
 unfold sameScalar sameGrad
 rw [tangent_bilinear];ring

lemma oppGrad_int(n:ℕ):Integrable (oppGrad (n+1)) RoundFive.angular:=by
 have H:Integrable (fun s:RoundFive.S=>∑i:Axis,normSq (tangentGradient (n+1) s i)) RoundFive.angular:=by
  simp_rw [tangent_norm_read]
  exact ((selected_integrable n).const_mul _).sub ((selected_integrable (n+1)).const_mul _)
 apply H.ofReal.congr
 filter_upwards with s
 unfold oppGrad
 push_cast
 apply sum_congr rfl
 intro i _
 rw [mul_comm,←normSq_eq_conj_mul_self] <;> rfl

def modeIntegral(L:ℝ)(x:Chart)(B C:Field)(k:ℕ)(same:Bool):ℂ:=
 (L^5:ℂ)*(∫s:RoundFive.S,
 bilinear (aScale L x) 3 (d5 B x) (d5 C x)*(if same then sameScalar k s else oppScalar k s)+
 bilinear (aScale L x) 2 (B x) (C x)/(L:ℂ)^2*(if same then sameGrad k s else oppGrad k s) ∂RoundFive.angular)

theorem same_angular_selection(L:ℝ)(x:Chart)(B C:Field)(n:ℕ):
 modeIntegral L x B C (n+1) true=0:=by
 unfold modeIntegral
 simp only [if_true]
 rw [integral_add ((sameScalar_int (n+1)).const_mul _) ((sameGrad_int n).const_mul _),
    integral_const_mul,integral_const_mul]
 unfold sameScalar sameGrad
 rw [same_harmonic_zero,same_gradient_zero]
 ring

theorem opposite_angular_read{L:ℝ}(hL:0<L)(x:Chart)(B C:Field)(n:ℕ):
 modeIntegral L x B C (n+1) false=
 (L^5:ℂ)*(externalAngularNorm (n+1):ℂ)*derivativeVertex L x (n+1) B C:=by
 unfold modeIntegral
 simp only [Bool.false_eq_true,ite_false]
 rw [integral_add ((oppScalar_int (n+1)).const_mul _) ((oppGrad_int n).const_mul _),
    integral_const_mul,integral_const_mul]
 unfold oppScalar oppGrad
 rw [opposite_harmonic,opposite_gradient]
 unfold derivativeVertex eigenvalue
 push_cast
 field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne']
 ring

theorem actual_mixed_cubic_zero{L:ℝ}(hL:0<L)(x:Chart)(hx:0<x 4)(n:ℕ)(B C:Field)
 (hB:massOp L B=cscale (Action.plusMass (n+1) L:ℂ) B)
 (hC:massOp L C=cscale (Action.minusMass (n+1) L:ℂ) C):
 modeIntegral L x B C (n+1) false=0:=by
 rw [opposite_angular_read hL,mixed_branch_zero hL x hx _ B C hB hC,mul_zero]

#print axioms same_angular_selection
#print axioms opposite_angular_read
#print axioms actual_mixed_cubic_zero
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
