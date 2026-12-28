import AdS5CFT4.Protected.EqualScalarExchangeContactRecurrence
import AdS5CFT4.Protected.UnequalMixedPosition
/-! Normalize the actual finite contact recurrence by the physical
external (p,p,r,r) distance prefactor. Every inverse ab distance
from the genuine KG response becomes exactly one +1,+1 shift on
the first pair, with unchanged cross ratios. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Witten Witten.Contact MeasureTheory
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open scoped BigOperators

def contactProfile(j r:ℕ)(hj:0<j)(hr:2≤r)(U V:ℝ):ℝ:=
 amplitudeScale (weights j r hj hr)*Four.Unequal.profile (weights j r hj hr) U V

def positionProfile(s r:ℕ)(hs:0<s)(hr:2≤r):ℕ→ℝ→ℝ→ℝ
 | 0=>fun U V=>contactProfile s r hs hr U V/(4*(s:ℝ)^2)
 | d+1=>fun U V=>(contactProfile (s+d+1) r (by omega) hr U V+
    (massSq (s+d+1)-massSq s)*positionProfile s r hs hr d U V)/(4*((s+d+1:ℕ):ℝ)^2)

lemma weight_raise(j r:ℕ)(hj:0<j)(hr:2≤r):
 raised (weights j r hj hr) .ab=weights (j+1) r (by omega) hr:=by
 unfold raised weights
 simp [Edge.incA,Edge.incB,Edge.incC,Edge.incE]

lemma external_advance(j r:ℕ)(hj:0<j)(hr:2≤r)(X:Four.Mellin.Six):
 externalScale (weights j r hj hr) X/X.ab=externalScale (weights (j+1) r (by omega) hr) X:=by
 rw [Mixed.external_lowered,weight_raise]

theorem actual_position_profile{s r:ℕ}(hs:0<s)(hr:2≤r)(d:ℕ){a b c e:E4}(h:Four.separated a b c e):
 let X:=orderedSix h
 diagram s d r a b c e=externalScale (weights (s+d+1) r (by omega) hr) X*
 positionProfile s r hs hr d X.crossU X.crossV:=by
 dsimp only
 let X:=orderedSix h
 have Q:X.ab≠0:=X.h1.ne'
 induction d with
 | zero=>
   rw [actual_base_contact hs hr,actual_unequal_profile _ h (contact_L1 hs hr h)]
   change (4*(s:ℝ)^2*X.ab)⁻¹*
     (amplitudeScale (weights s r hs hr)*externalScale (weights s r hs hr) X*Four.Unequal.profile (weights s r hs hr) X.crossU X.crossV)=_
   unfold positionProfile contactProfile
   simp only [Nat.add_zero]
   rw [show (4*(s:ℝ)^2*X.ab)⁻¹*
     (amplitudeScale (weights s r hs hr)*externalScale (weights s r hs hr) X*Four.Unequal.profile (weights s r hs hr) X.crossU X.crossV)=
     (externalScale (weights s r hs hr) X/X.ab)*
      (amplitudeScale (weights s r hs hr)*Four.Unequal.profile (weights s r hs hr) X.crossU X.crossV/(4*(s:ℝ)^2)) by
      simp [div_eq_mul_inv,mul_inv_rev];ring,external_advance]
 | succ d ih=>
   let j:=s+d+1
   have hj:0<j:=by unfold j;omega
   rw [actual_step_contact hs hr d h,actual_unequal_profile _ h (contact_L1 hj hr h),ih]
   change (4*(j:ℝ)^2*X.ab)⁻¹*
     (amplitudeScale (weights j r hj hr)*externalScale (weights j r hj hr) X*Four.Unequal.profile (weights j r hj hr) X.crossU X.crossV+
     (massSq j-massSq s)*(externalScale (weights j r hj hr) X*positionProfile s r hs hr d X.crossU X.crossV))=
     externalScale (weights (j+1) r (by omega) hr) X*_
   have E:externalScale (weights (j+1) r (by omega) hr) X=externalScale (weights j r hj hr) X/X.ab:=(external_advance j r hj hr X).symm
   rw [E]
   change _ = (externalScale (weights j r hj hr) X/X.ab)*
     ((contactProfile j r hj hr X.crossU X.crossV+(massSq j-massSq s)*positionProfile s r hs hr d X.crossU X.crossV)/(4*(j:ℝ)^2))
   unfold contactProfile
   simp [div_eq_mul_inv,mul_inv_rev]
   ring

#print axioms actual_position_profile
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
