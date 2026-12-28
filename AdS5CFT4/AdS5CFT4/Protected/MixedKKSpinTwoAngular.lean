import AdS5CFT4.Protected.MixedKKCanonicalVector
import AdS5CFT4.Protected.KKSpinTwoChartRead
/-! The actual spin-two harmonic in the (2,p) mixed channel.
AF hep-th/9907085v2 §5.1 supplies the *independent reduced IIB
interaction* and §3.25 the quadratic tensor coefficient.
Evaluate the true extremal angular overlap, including its
Hermitian norm and vanishing of the k=p,p+2 bare vertices.
No claim about zeros after possible extremal boundary terms. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.SpinTwo
open Real MeasureTheory RoundFive ChiralKK
open VectorVertex
open scoped ComplexConjugate
def angular(n:ℕ):ℂ:=∫ s:S,harmonic ep s^2*harmonic (bar6 ep) s^(n+2)*harmonic ep s^n ∂RoundFive.angular
lemma ep_norm:scalar ep ep=0 ∧ scalar ep (bar6 ep)=2:=⟨tests.1,balancing.2.2.2.2.2.2.1⟩
lemma barbar(u:Six):bar6 (bar6 u)=u:=by ext i;simp [bar6]
theorem actual_angular(n:ℕ):
 angular n=(sphereTwo (n+2):ℂ)*2^(n+2) ∧
 normScalar 2 ep=4*(sphereTwo 2:ℂ) ∧
 normScalar (n+2) (bar6 ep)=(sphereTwo (n+2):ℂ)*2^(n+2) ∧
 normScalar n ep=(sphereTwo n:ℂ)*2^n:=by
 obtain ⟨h,e⟩:=ep_norm
 have hb:scalar (bar6 ep) (bar6 ep)=0:=by rw [←bilinear_bar,h,map_zero]
 refine ⟨?_,?_,?_,?_⟩
 · unfold angular
   rw [show (fun s:S=>harmonic ep s^2*harmonic (bar6 ep) s^(n+2)*harmonic ep s^n)=
     (fun s:S=>harmonic ep s^(n+2)*harmonic (bar6 ep) s^(n+2)) by
        funext s;rw [pow_add];ring,two_null ep (bar6 ep) h hb,e]
 · rw [normScalar_read 2 ep h,e];ring
 · rw [normScalar_read _ _ hb,barbar,scalar_symm (bar6 ep) ep,e]
 · rw [normScalar_read _ _ h,e]
def strengthSq(n:ℕ):ℝ:=(angular n).re^2/((normScalar 2 ep).re*(normScalar (n+2) (bar6 ep)).re*(normScalar n ep).re)
theorem angular_ratio(n:ℕ):strengthSq n=6*((n:ℝ)+1)*((n:ℝ)+2)/(π^3*((n:ℝ)+3)*((n:ℝ)+4)):=by
 obtain ⟨h,A,B,C⟩:=actual_angular n
 rw [strengthSq,h,A,B,C]
 simp only [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_pow,Complex.ofReal_re]
 unfold sphereTwo
 norm_num [pow_add]
 push_cast
 have hp:0<(2:ℝ)^n:=by positivity
 field_simp [pi_ne_zero,hp.ne'] <;>ring
def AF_tensor(a b k:ℝ):ℝ:=4*(sumK a b k+2)*(sumK a b k+4)*alpha3 a b k*(alpha3 a b k-1)/((a+1)*(b+1))
theorem AF_selection {p:ℝ}(hp:2≤p):
 AF_tensor 2 p (p-2)=32*(p+2)/3 ∧ AF_tensor 2 p p=0 ∧ AF_tensor 2 p (p+2)=0:=by
 unfold AF_tensor sumK alpha3
 have q:p+1≠0:=by linarith
 constructor
 · field_simp [q];ring
 constructor <;>field_simp [q] <;>ring
/-- AF §3.25 TT tensor kinetic −(∇φ)²/4; both cross terms in
the action ∇s^I ∇s^J are present. Einstein prefactor comes
from quantized 10d D3 flux, independently of this observable. -/
def canonicalSq (N n:ℕ):ℝ:=(2*AF_tensor 2 ((n:ℝ)+2) (n:ℝ))^2*strengthSq n/
 (prefactor N*scalarKinetic 2*scalarKinetic ((n:ℝ)+2)*(1/2))
theorem canonical (N n:ℕ)(hn:0<N):canonicalSq N n=16*π^2/(N:ℝ)^2:=by
 have hp:2≤(n:ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
 have e:= (AF_selection hp).1
 rw [add_sub_cancel_right] at e
 rw [canonicalSq,e,angular_ratio]
 unfold prefactor scalarKinetic
 have nN:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 field_simp [nN,pi_ne_zero]
 ring_nf
 have q:0<2+(n:ℝ)*3+(n:ℝ)^2:=by positivity
 field_simp [q.ne'] <;>ring
end AdS5CFT4.Protected.MixedExchange.SpinTwo
#print axioms AdS5CFT4.Protected.MixedExchange.SpinTwo.actual_angular
#print axioms AdS5CFT4.Protected.MixedExchange.SpinTwo.canonical
