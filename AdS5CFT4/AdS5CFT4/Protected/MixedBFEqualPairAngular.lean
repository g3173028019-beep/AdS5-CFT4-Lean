import AdS5CFT4.Protected.MixedKKOriginalVertices

/-! Degree-two harmonic sewing for the independent (22)(pp) channel.
Both normalized vertices are the same actual LMRS harmonic invariant
with the internal leg of degree 2, regardless of the other pair
charge p. Thus the inverse *degree-2* metric, with its nontrivial
SO(6) trace subtraction, is used here; it is not the degree-p
metric of the other crossed channels. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.EqualPair
open RoundFive ChiralKK Real Witten Witten.Contact
open AdS5CFT4.Protected.MixedExchange

def sewn(N n:ℕ)(a b c e:Six):ℂ:=
 ((sqrt 2*2/N*(sqrt 2*((n:ℝ)+2)/N):ℝ):ℂ)*
 (scalar a b*scalar c e^(n+1))*projectedDual 0 a b (shellSlot 0 c e)

theorem actual_degree_two_metric(a b c e:Six)(hb:scalar b b=0)(he:scalar e e=0):
 projectedDual 0 a b (shellSlot 0 c e)=
 (scalar a c*scalar b e+scalar a e*scalar b c-scalar a b*scalar c e/3)/2:=by
 rw [inverse_metric _ _ _ _ _ hb he]
 unfold exchangeTensor;norm_num;ring

theorem equal_pair_tensor{N:ℕ}(hN:0<N)(n:ℕ)(a b c e:Six)(hb:scalar b b=0)(he:scalar e e=0):
 sewn N n a b c e=
 4*((n:ℂ)+2)/(N:ℂ)^2*(scalar a b*scalar c e^(n+1))*
 (scalar a c*scalar b e+scalar a e*scalar b c-scalar a b*scalar c e/3)/2:=by
 rw [sewn,actual_degree_two_metric _ _ _ _ hb he]
 push_cast
 have h:((sqrt (2:ℝ):ℂ)^2)=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(2:ℝ))
 have Q:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 rw [div_mul_eq_mul_div]
 field_simp [Q]
 ring_nf
 rw [h];ring
theorem selected_equal_pair{N:ℕ}(hN:0<N)(n:ℕ):
 sewn N n em ep ep em=4*((n:ℂ)+2)/(3*(N:ℂ)^2):=by
 rw [equal_pair_tensor hN _ _ _ _ _ tests.1 tests.2.1]
 simp only [tests.1,tests.2.1,tests.2.2.1,tests.2.2.2,one_pow,one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add]
 have Q:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 field_simp [Q];ring
#print axioms actual_degree_two_metric
#print axioms equal_pair_tensor
#print axioms selected_equal_pair
end AdS5CFT4.Protected.MixedExchange.EqualPair
