import AdS5CFT4.Protected.ExtremalKKSlope
import AdS5CFT4.Protected.ExtremalContactBoundaryAtom
import AdS5CFT4.Protected.ExtremalUnregulated
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # The regulated extremal matching and the precise remaining scheme question
Under the standard first-order LMRS rational coupling the extremal correlator
has the expected unit coefficient and factorized boundary dependence. The
specified action/prescription genuinely matters: an entire perturbation
of a cubic coefficient can vanish at *every* integer KK charge and at the
extremal point, yet change the finite boundary residue. This is ambiguity
of interpolation using the integer on-shell data alone, not a claim that a
fully specified IIB variational problem has an arbitrary physical answer.
Compare D'Hoker–Freedman–Mathur–Matusis–Rastelli, hep-th/9908160. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Filter Set Witten Witten.Contact ChiralKK RoundFive
open scoped Topology
def scheme (b p q r:ℝ):ℝ:=p*(slope p q r+b*sinc (p*π))
lemma scheme_integer (b:ℝ) (n:ℕ) (q r:ℝ):scheme b n q r=scheme 0 n q r:=by
 by_cases h:n=0
 · simp [scheme,h]
 · have hn:(n:ℝ)*π≠0:=mul_ne_zero (by exact_mod_cast h) pi_ne_zero
   simp [scheme,sinc_of_ne_zero hn,sin_nat_mul_pi]
lemma scheme_analytic_difference (b p q r:ℝ):
 scheme b p q r-scheme 0 p q r=b*sin (p*π)/π:=by
 by_cases h:p=0
 · simp [scheme,h]
 · unfold scheme;rw [sinc_of_ne_zero (mul_ne_zero h pi_ne_zero)];field_simp [pi_ne_zero,h];ring
theorem scheme_residue (b:ℝ) {q r:ℝ} (hq:2≤q) (hr:2≤r) {x y w:E4}
 (hxy:x≠y) (hyw:y≠w) (hxw:x≠w) (F:Point 4→ℝ) (hf:Measurable F) (hc:ContinuousAt F (0,w))
 {B:ℝ} (bd:∀Z,|F Z|≤B):
 Tendsto (fun p=>scheme b p q r*(∫Z,F Z*density p q r x y w Z ∂halfSpace 4))
 (𝓝[>] 0) (𝓝 ((slope 0 q r+b)*F (0,w)*residue q r x y w)):=by
 have c:ContinuousAt (fun p=>slope p q r+b*sinc (p*π)) 0:=
   (continuous_slope hq hr).add (continuousAt_const.mul (continuous_sinc.continuousAt.comp (continuousAt_id.mul_const π)))
 have lim:=(c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).mul (residual_atom hq hr hxy hyw hxw F hf hc bd)
 rw [zero_mul,sinc_zero,mul_one,←mul_assoc] at lim
 apply lim.congr;intro p;unfold scheme;ring
def unitPath (N q r:ℕ) (b p:ℝ) (x y w:E4) (F:Point 4→ℝ):ℝ:=
 (2*prefactor N*sphereTriple 0 q r*source r*source q*source (q+r)/unitDen N q r)*
 (scheme b p q r*(∫Z,F Z*density p q r x y w Z ∂halfSpace 4))
theorem standard_extremal {N:ℕ} (hN:0<N) (q r:ℕ) (hq:2≤q) (hr:2≤r)
 {x y w:E4} (hxy:x≠y) (hyw:y≠w) (hxw:x≠w) (F:Point 4→ℝ) (hf:Measurable F)
 (hc:ContinuousAt F (0,w)) {B:ℝ} (bd:∀Z,|F Z|≤B):
 Tendsto (fun p=>unitPath N q r 0 p x y w F) (𝓝[>] 0)
 (𝓝 (sqrt ((q:ℝ)*r*(q+r))/N*F (0,w)*shape0 q r x y w)):=by
 have c:=scheme_residue 0 (q:=(q:ℝ)) (r:=(r:ℝ)) (by exact_mod_cast hq) (by exact_mod_cast hr) hxy hyw hxw F hf hc bd
 have g:=c.const_mul (2*prefactor N*sphereTriple 0 q r*source r*source q*source (q+r)/unitDen N q r)
 rw [←normalized_extreme hN q r hq hr,residue_shape,add_zero] at *
 unfold extremalStrength
 convert g using 2 <;> first | rfl | ring
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.scheme_integer
#print axioms AdS5CFT4.Protected.Extreme.standard_extremal
