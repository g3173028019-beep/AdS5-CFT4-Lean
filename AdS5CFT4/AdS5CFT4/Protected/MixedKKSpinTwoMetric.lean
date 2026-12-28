import AdS5CFT4.Protected.MixedKKSpinTwoThree
import AdS5CFT4.Protected.MixedKKMeasuredMetric
/-! General null-polarization angular spin-two source and sewing,
not a fit to ep/bar(ep). All overlap coefficients are the original
round S⁵ measure. A separate actual Fischer reproducing theorem
identifies the same source functional on every homogeneous polynomial.
The full traceless null span in degrees ≥2 is the independent
SUSY.Polarized.nullSpan_eq_traceless result. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.SpinTwo
open RoundFive Real MeasureTheory VectorVertex
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
lemma extreme_moment(n:ℕ):sphereTriple 2 n 0=sphereTwo (n+2):=by
 unfold sphereTriple sphereTwo magnitude
 simp only [Nat.add_zero,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.cast_ofNat]
 rw [show 2+n=n+2 by omega,show n+2+2=n+4 by omega]
 simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one]
 field_simp [show (n.factorial:ℝ)≠0 by positivity] <;>ring
def spinSource(n:ℕ)(u v w:Six):ℂ:=
 ∫ s:S,harmonic u s^2*harmonic v s^(n+2)*harmonic w s^n ∂RoundFive.angular
theorem actual_source(n:ℕ)(u v w:Six)(hu:scalar u u=0)(hv:scalar v v=0)(hw:scalar w w=0):
 spinSource n u v w=(sphereTwo (n+2):ℂ)*scalar u v^2*scalar v w^n:=by
 have e:=all_null u v w hu hv hw 2 n 0
 unfold spinSource;simpa [tensorInvariant,extreme_moment,show 2+n=n+2 by omega,mul_assoc] using e
def factor(n:ℕ):ℝ:=sphereTwo (n+2)/sphereTwo n
def representer(n:ℕ)(u v:Six)(s:S):ℂ:=conj ((factor n:ℂ)*scalar u v^2)*harmonic (bar6 v) s^n
lemma sphere_pos(n:ℕ):0<sphereTwo n:=by unfold sphereTwo;positivity
lemma conjugate_rep(n:ℕ)(u v:Six)(s:S):
 conj (representer n u v s)=(factor n:ℂ)*scalar u v^2*harmonic v s^n:=by
 unfold representer
 rw [map_mul,starRingEnd_self_apply,map_pow,harmonic,bilinear_bar,real_fixed,barbar];rfl
theorem measured_dual(n:ℕ)(u v w:Six)(hu:scalar u u=0)(hv:scalar v v=0)(hw:scalar w w=0):
 (∫ s:S,conj (representer n u v s)*harmonic w s^n ∂RoundFive.angular)=spinSource n u v w:=by
 simp_rw [conjugate_rep]
 rw [show (fun s:S=>(factor n:ℂ)*scalar u v^2*harmonic v s^n*harmonic w s^n)=
  (fun s:S=>((factor n:ℂ)*scalar u v^2)*(harmonic v s^n*harmonic w s^n)) by funext;ring,
  integral_const_mul,two_null v w hv hw,actual_source n u v w hu hv hw]
 unfold factor; push_cast
 have d:(sphereTwo n:ℂ)≠0:=by exact_mod_cast (sphere_pos n).ne'
 field_simp [d] <;>ring
theorem physical_sewing(n:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 (∫s:S,conj (representer n u v s)*representer n (bar6 w) (bar6 z) s ∂RoundFive.angular)=
 ((sphereTwo (n+2)^2/sphereTwo n:ℝ):ℂ)*
 (scalar u v)^2*(scalar w z)^2*(scalar v z)^n:=by
 have e(s:S):representer n (bar6 w) (bar6 z) s= (factor n:ℂ)*scalar w z^2*harmonic z s^n:=by
   unfold representer
   rw [barbar,map_mul,map_pow,←bilinear_bar,starRingEnd_self_apply]
   simp
 simp_rw [conjugate_rep,e]
 rw [show (fun s:S=>(factor n:ℂ)*scalar u v^2*harmonic v s^n*((factor n:ℂ)*scalar w z^2*harmonic z s^n))=
  (fun s:S=>((factor n:ℂ)^2*scalar u v^2*scalar w z^2)*(harmonic v s^n*harmonic z s^n)) by funext;ring,
  integral_const_mul,two_null v z hv hz]
 unfold factor; push_cast
 have d:(sphereTwo n:ℂ)≠0:=by exact_mod_cast (sphere_pos n).ne'
 field_simp [d] <;>ring
open KK.Polarization MvPolynomial in
theorem original_fischer(n:ℕ)(u v:Six)(f:P)(h:f.IsHomogeneous n):
 Gaussian.inner (C (conj (scalar u v^2))*lin (bar v)^n) f=
 scalar u v^2*(n.factorial:ℂ)*eval v f:=by
 rw [scale_left,starRingEnd_self_apply,reproduce n v f h]
 ring
end AdS5CFT4.Protected.MixedExchange.SpinTwo
#print axioms AdS5CFT4.Protected.MixedExchange.SpinTwo.measured_dual
#print axioms AdS5CFT4.Protected.MixedExchange.SpinTwo.physical_sewing
#print axioms AdS5CFT4.Protected.MixedExchange.SpinTwo.original_fischer
