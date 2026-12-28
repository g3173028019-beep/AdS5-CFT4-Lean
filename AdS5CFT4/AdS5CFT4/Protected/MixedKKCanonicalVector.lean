import AdS5CFT4.Protected.MixedKKCanonicalAngular
import AdS5CFT4.Protected.ChiralTreeNormalization
/-! Canonical 5d coupling with fixed kinetic convention −(∂s)²/2
and −F²/4, for the s₂ ↔∂ sₚ component. The vector and scalar quadratic
actions and the cubic spherical integral have the same ten-dimensional
normalization. This is not yet a unit-normalized boundary OPE. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.VectorVertex
open RoundFive ChiralKK Real
def rawStrengthSq(n:ℕ):ℝ:=(original_t n balanced em ep ez).re^2/
 ((normScalar 2 balanced).re*(normScalar (n+2) em).re*(normHook n ep ez).re)
private lemma sphere_step(n:ℕ):
 sphereTwo (n+2)=sphereTwo (n+1)*(((n:ℝ)+2)/(2*((n:ℝ)+4))):=by
 unfold sphereTwo;push_cast;simp only [pow_succ]
 have a:(n:ℝ)+1+1≠0:=by positivity
 field_simp <;>ring
theorem measured_square(n:ℕ):rawStrengthSq n=12*((n:ℝ)+1)/(π^3*((n:ℝ)+4)):=by
 obtain ⟨a,b,c,d⟩:=actual_weights n
 rw [rawStrengthSq,a,b,c,d]
 push_cast
 simp only [←Complex.ofReal_ofNat,←Complex.ofReal_one,←Complex.ofReal_natCast,
  ←Complex.ofReal_add,←Complex.ofReal_div,←Complex.ofReal_mul,←Complex.ofReal_pow,Complex.ofReal_re]
 have h:sphereTwo (n+1)≠0:=by unfold sphereTwo;positivity
 rw [sphere_step,show sphereTwo 2=π^3/24 by norm_num [sphereTwo]; ring]
 rw [one_div,inv_pow]
 field_simp [h,pi_ne_zero] <;> ring
def scalarKinetic(k:ℝ):ℝ:=32*k*(k-1)*(k+2)/(k+1)
def vectorKinetic(k:ℝ):ℝ:=(k+1)/(2*(k+2))
/-- Degree-k geometric vector enters the mixed metric/five-form
quadratic identity with exactly this coefficient. -/
lemma from_quadratic {k:ℝ}(hk:1≤k)(B P X Y:ℝ):
 KK.RVector.kinetic (KK.RVector.level k) X Y+KK.RVector.mass (KK.RVector.level k) B P=
 vectorKinetic k*KK.RVector.proca (k^2-1) (KK.RVector.light k B P) (KK.RVector.light k X Y)+
 ((k+3)/(2*(k+2)))*KK.RVector.proca ((k+3)*(k+5)) (KK.RVector.heavy k B P) (KK.RVector.heavy k X Y):=
 KK.RVector.diagonal hk _ _ _ _
def canonicalSq (N n:ℕ):ℝ:=let p:ℝ:=(n:ℝ)+2
 AF_light 2 p (p-1)^2*rawStrengthSq n/(prefactor N*scalarKinetic 2*scalarKinetic p*vectorKinetic (p-1))
theorem canonical (N n:ℕ)(hn:0<N):canonicalSq N n=2*π^2*((n:ℝ)+2)^2/(N:ℝ)^2:=by
 have hp:2≤(n:ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
 unfold canonicalSq
 dsimp only
 rw [(AF_selection hp).1,measured_square]
 unfold prefactor scalarKinetic vectorKinetic
 have nN:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 field_simp [pi_ne_zero,nN] <;>ring_nf
 have q:0<2+(n:ℝ)*3+(n:ℝ)^2:=by positivity
 field_simp [q.ne'] <;>ring
end AdS5CFT4.Protected.MixedExchange.VectorVertex
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.measured_square
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.canonical
