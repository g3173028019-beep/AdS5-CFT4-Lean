import AdS5CFT4.Protected.RoundFiveRaisedAllPairs
import AdS5CFT4.Protected.ChargeFourFischerMetric

/-! Full real S⁵ scalar cubic covector pp→4 for p=k+2, including
all repeated angular contractions. Every target harmonic of degree
four is admitted, not merely a special null polarization. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ChargeFour
open KK.Polarization RoundFive MvPolynomial Finset MeasureTheory
open RoundFive.GeneralMoment AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate

def pairPoly(k:ℕ)(u v:Six):P:=lin (bar u)^(k+2)*lin (bar v)^(k+2)
def pairFactor(k:ℕ):ℂ:=(2:ℂ)^k*(((k+2).factorial:ℂ)/2)^2

def pairSource(k:ℕ)(u v:Six)(F:P):ℂ:=∫s:S,harmonic u s^(k+2)*harmonic v s^(k+2)*eval (real6 s) F ∂angular

lemma pair_poly_hom(k:ℕ)(u v:Six):(pairPoly k u v).IsHomogeneous (4+2*k):=by
 unfold pairPoly
 convert ((lin_hom (bar u)).pow (k+2)).mul ((lin_hom (bar v)).pow (k+2)) using 1 <;>omega

lemma pair_poly_read(k:ℕ)(u v:Six)(s:S):
 conj (eval (real6 s) (pairPoly k u v))=harmonic u s^(k+2)*harmonic v s^(k+2):=by
 unfold pairPoly harmonic
 simp only [map_mul,map_pow,read_lin]
 have H(a:Six):conj (scalar (bar a) (real6 s))=scalar a (real6 s):=by simp [scalar,bar,map_sum,map_mul,real6_conj]
 rw [H,H]

lemma pair_factor_step(k:ℕ):pairFactor (k+1)=2*((k:ℂ)+3)^2*pairFactor k:=by
 unfold pairFactor
 rw [show k+1+2=k+2+1 by omega,Nat.factorial_succ (k+2),pow_succ]
 push_cast;ring

lemma lap_pair_poly(k:ℕ)(u v:Six)(hu:scalar u u=0)(hv:scalar v v=0):
 lap (pairPoly (k+1) u v)=C (2*((k:ℂ)+3)^2*conj (scalar u v))*pairPoly k u v:=by
 unfold pairPoly
 rw [lap_pair_pow _ _ _ _ (bar_null hu) (bar_null hv),barScalar]
 simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
 congr 1
 ring

/-- Repeated actual trace contractions on the pp source produce its
degree-four representative, with an independently evaluated factorial. -/
theorem actual_pair_lap(k:ℕ)(u v:Six)(hu:scalar u u=0)(hv:scalar v v=0):
 lapIter k (pairPoly k u v)=C (pairFactor k*(conj (scalar u v))^k)*mark4 (bar u) (bar v):=by
 induction k with
 | zero=>simp [lapIter,pairPoly,pairFactor,mark4,Nat.factorial_succ]
 | succ k IH=>
  rw [lapIter_succ,lap_pair_poly k u v hu hv,C_mul',map_smul,IH,←C_mul',←mul_assoc,←map_mul,pair_factor_step,pow_succ]
  congr 1;ring

lemma real_pair_factor(k:ℕ):conj (pairFactor k)=pairFactor k:=by
 simp only [pairFactor,map_mul,map_pow,map_div₀,map_natCast,map_ofNat]

lemma normalized_pair_source_pref(k:ℕ):conj ((harmonicScale (4+k):ℂ)/((2:ℂ)^k*(k.factorial:ℂ)))=
 (harmonicScale (4+k):ℂ)/((2:ℂ)^k*(k.factorial:ℂ)):=by
 simp only [map_div₀,Complex.conj_ofReal,map_mul,map_pow,map_ofNat,map_natCast]

theorem actual_pair_covector(k:ℕ)(u v:Six)(F:P)(hu:scalar u u=0)(hv:scalar v v=0)(HF:F.IsHomogeneous 4)(L:lap F=0):
 pairSource k u v F=(harmonicScale (4+k):ℂ)/((2:ℂ)^k*(k.factorial:ℂ))*
   (pairFactor k*(scalar u v)^k)*Gaussian.inner (slot4 (bar u) (bar v)) F:=by
 have H:=congrArg conj (measured_raised_all 4 k F (pairPoly k u v) HF (pair_poly_hom k u v) L)
 rw [←integral_conj,map_mul,normalized_pair_source_pref,inner_conj,actual_pair_lap k u v hu hv,scale_left,map_mul,real_pair_factor,map_pow,Complex.conj_conj,←projection_metric u v F L] at H
 simp only [map_mul,Complex.conj_conj,pair_poly_read] at H
 unfold pairSource
 have E(s:S):harmonic u s^(k+2)*harmonic v s^(k+2)*eval (real6 s) F=eval (real6 s) F*(harmonic u s^(k+2)*harmonic v s^(k+2)):=by ring
 simp_rw [E]
 rw [H];ring

/-- Raw spherical sewing between two literal pp sources and the exact
projected degree-four harmonic from another pair. -/
theorem measured_sewn(k:ℕ)(u v w z:Six)(hu:scalar u u=0)(hv:scalar v v=0)(hw:scalar w w=0)(hz:scalar z z=0):
 pairSource k u v (slot4 w z)=(harmonicScale (4+k):ℂ)/((2:ℂ)^k*(k.factorial:ℂ))*
 (pairFactor k*(scalar u v)^k)*(24*tensor4 u v w z):=by
 rw [actual_pair_covector k u v _ hu hv (slot4_hom w z) (harmonic_slot4 w z hw hz),actual_tensor4 u v w z hu hv hw hz]

#print axioms actual_pair_lap
#print axioms actual_pair_covector
#print axioms measured_sewn
end AdS5CFT4.Protected.MixedExchange.ChargeFour
