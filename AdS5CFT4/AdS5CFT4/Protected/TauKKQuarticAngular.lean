import AdS5CFT4.Protected.IIBExternalAngularGradient
/-! The true angular quartic norm of a nonzero highest-weight
S⁵ saxion-axion mode and its independently measured gradient
insertion. The actual induced tangent projection is used, not
an angular Laplace eigenvalue substituted into the nonlinear
product by assumption. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
open Complex Real MeasureTheory Finset InternalTwo
open scoped Classical

lemma mode_product(a b:ℕ)(s:RoundFive.S):
 normSq (selectedGlobal a s)*normSq (selectedGlobal b s)=normSq (selectedGlobal (a+b) s):=by
 unfold selectedGlobal
 rw [pow_add,normSq_mul]

def angularFour(k:ℕ):ℝ:=∫s:RoundFive.S,(normSq (selectedGlobal k s))^2 ∂RoundFive.angular
def angularDerivFour(k:ℕ):ℝ:=∫s:RoundFive.S,normSq (selectedGlobal k s)*
 (∑i:Axis,normSq (tangentGradient k s i)) ∂RoundFive.angular

lemma angular_four_read(k:ℕ):angularFour k=externalAngularNorm (2*k):=by
 unfold angularFour externalAngularNorm
 simp_rw [pow_two,mode_product,show k+k=2*k by omega]

lemma derivative_product_read(n:ℕ)(s:RoundFive.S):
 normSq (selectedGlobal (n+1) s)*(∑i:Axis,normSq (tangentGradient (n+1) s i))=
 ((n:ℝ)+1)^2/2*normSq (selectedGlobal (2*n+1) s)-((n:ℝ)+1)^2*normSq (selectedGlobal (2*n+2) s):=by
 rw [tangent_norm_read,mul_sub,mul_left_comm (normSq (selectedGlobal (n+1) s)),mode_product,
   mul_left_comm (normSq (selectedGlobal (n+1) s)),mode_product]
 rw [show n+1+n=2*n+1 by omega,show n+1+(n+1)=2*n+2 by omega]

theorem actual_derivative_integral(n:ℕ):
 angularDerivFour (n+1)=((n:ℝ)+1)*((n:ℝ)+3)*angularFour (n+1):=by
 unfold angularDerivFour
 simp_rw [derivative_product_read]
 rw [integral_sub ((selected_integrable (2*n+1)).const_mul _) ((selected_integrable (2*n+2)).const_mul _),
   integral_const_mul,integral_const_mul,←externalAngularNorm,←externalAngularNorm,angular_four_read]
 rw [show 2*(n+1)=2*n+2 by omega]
 simp only [external_measured_norm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
 have H:(4:ℝ)^(2*n)≠0:=by positivity
 field_simp [H]
 ring

theorem quartic_normal_ratio(k:ℕ):
 angularFour k/(externalAngularNorm k)^2=
 ((k:ℝ)+1)^2*((k:ℝ)+2)^2/(2*π^3*(2*k+1)*(2*k+2)):=by
 rw [angular_four_read,external_measured_norm,external_measured_norm]
 simp only [Nat.cast_mul,Nat.cast_ofNat]
 have E:(4:ℝ)^(2*k)=((4:ℝ)^k)^2:=by rw [mul_comm 2 k,pow_mul]
 -- Cancel actual normalization of (x₁+i x₂)/2 in the chosen wave.
 rw [E]
 field_simp [Real.pi_ne_zero,show (4:ℝ)^k≠0 by positivity,
   show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity,
   show 2*(k:ℝ)+1≠0 by positivity,show 2*(k:ℝ)+2≠0 by positivity]

#print axioms actual_derivative_integral
#print axioms quartic_normal_ratio
end AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
