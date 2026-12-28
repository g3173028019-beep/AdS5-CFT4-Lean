import AdS5CFT4.Protected.TwoFormMarkedTrace
/-! Actual finite free colour transfer with one F and k=n+1 ordinary
complex scalars. The declared free normalization is the seed trace
with n scalar factors rescaled by 2π/√N. Its finite-N U(N) norm and
true planar limit are derived by the Gaussian measure, independent
of any KK source matching. The SU(N) k=1 subtraction was handled
separately; higher-charge traceless projection and interacting
superdescendant completion remain distinct. -/
noncomputable section
namespace AdS5CFT4.Protected.TwoFormFree.Marked
open AdS5CFT4.Protected
open AdS5CFT4.Perturbative.TwoFlavorWick
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (EdgeColor)
open MeasureTheory MvPolynomial Complex Filter Real
open scoped Classical ComplexConjugate Topology
def measuredTransfer(N n:ℕ)(F Z:ℂ):ℂ:=
 ∫X:EdgeColor (N+N)→ℂ,
  conj (eval X (operator (N:=N) (marker n) (finRotate (n+2))))*
  eval (scaleBlock N F Z X) (operator (N:=N) (marker n) (finRotate (n+2)))
   ∂Gaussian.ensemble (EdgeColor (N+N))
theorem true_transferred_trace(N n:ℕ)(F Z:ℂ):measuredTransfer N n F Z=(F*Z^(n+1))*actualGram N n:=by
 unfold measuredTransfer
 simp_rw [actual_operator_transfer]
 have E(X:EdgeColor (N+N)→ℂ):
   conj (eval X (operator (N:=N) (marker n) (finRotate (n+2))))*
   ((F*Z^(n+1))*eval X (operator (N:=N) (marker n) (finRotate (n+2))))=
   (F*Z^(n+1))*(conj (eval X (operator (N:=N) (marker n) (finRotate (n+2))))*
     eval X (operator (N:=N) (marker n) (finRotate (n+2)))):=by ring
 simp_rw [E]
 rw [integral_const_mul]
 rfl
def scaledFree(N n:ℕ)(t:ℝ):ℂ:=
 ((4*(π:ℂ)^2)^n/(N:ℂ)^n)*measuredTransfer N n (chiralFF t 1 (-1):ℂ) (freeScalar t:ℂ)/(N:ℂ)^2
lemma actual_scale(N n:ℕ)(hN:0<N)(t:ℝ)(ht:t≠0):
 scaledFree N n t= -(actualGram N n/(N:ℂ)^(n+2))/(8*(π:ℂ)^4*(t:ℂ)^(2*(n+3))):=by
 unfold scaledFree
 rw [true_transferred_trace,opposite_chirality t ht,freeScalar]
 push_cast
 have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 have T:(t:ℂ)≠0:=by exact_mod_cast ht
 have M:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 rw [show 2*(n+3)=2*n+6 by omega]
 simp only [div_pow,one_pow,mul_pow,←pow_mul,pow_add,pow_succ]
 field_simp [P,T,M] <;>ring
/-- Actual measured fixed-n planar response of the free marked seed. -/
theorem true_free_planar(n:ℕ)(t:ℝ)(ht:t≠0):
 Tendsto (fun N:ℕ=>scaledFree N n t) atTop (𝓝 (-1/(8*(π:ℂ)^4*(t:ℂ)^(2*(n+3))))):=by
 have A:=((exact_planar_marker n).neg).div_const (8*(π:ℂ)^4*(t:ℂ)^(2*(n+3)))
 apply A.congr'
 filter_upwards [eventually_ge_atTop 1] with N hN
 exact (actual_scale N n (by omega) t ht).symm
end AdS5CFT4.Protected.TwoFormFree.Marked
#print axioms AdS5CFT4.Protected.TwoFormFree.Marked.true_transferred_trace
#print axioms AdS5CFT4.Protected.TwoFormFree.Marked.true_free_planar
