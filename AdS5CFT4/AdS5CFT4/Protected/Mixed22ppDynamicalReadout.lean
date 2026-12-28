import AdS5CFT4.Protected.Mixed22ppDynamicalShift

/-! The original RZ Ward shift, including its Gamma factors, is
the actually integrated real transform of each position monomial
times the positive D-function representative of the reduced seed.
The domains are separate; the actual tree sum and free/rational
correlator are not asserted equal by this local correspondence. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Dynamical
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.SUSY.MixedWardMellin (shift)

def originalGamma(a b c d:ℝ):ℝ:=Gamma a*Gamma b*Gamma d^2*Gamma c^2

theorem actual_Ward_term(q:SeedStrip)(i j:ℕ)(hij:i+j≤2)
 (ha:shiftedA q i≠0)(ha1:shiftedA q i+1≠0)
 (hb:shiftedB q i≠0)(hb1:shiftedB q i+1≠0)
 (hc:shiftedC q i j≠0)(hc1:shiftedC q i j+1≠0)
 (hd:shiftedD q j≠0)(hd1:shiftedD q j+1≠0):
 Integrable (sourceWeighted q.n (shiftedC q i j) (shiftedD q j) (wardShift q.n i j)) pairs ∧
 (∫uv,sourceWeighted q.n (shiftedC q i j) (shiftedD q j) (wardShift q.n i j) uv ∂pairs)=
 originalGamma (shiftedA q i) (shiftedB q i) (shiftedC q i j) (shiftedD q j)*
 shift (shiftedA q i) (shiftedB q i) (shiftedD q j) (shiftedC q i j) i j:=by
 have H:=actual_shifted_transform q i j
 change Integrable (sourceWeighted q.n (shiftedC q i j) (shiftedD q j) (wardShift q.n i j)) pairs ∧
  (∫uv,sourceWeighted q.n (shiftedC q i j) (shiftedD q j) (wardShift q.n i j) uv ∂pairs)=
  q.shiftedGamma*AdS5CFT4.SUSY.MixedWardMellin.seed q.a q.d q.c at H
 refine ⟨H.1,?_⟩
 rw [H.2,actual_shifted_gamma q i j hij ha ha1 hb hb1 hc hc1 hd hd1]
 unfold shift originalGamma
 have S:shiftedA q i+(i:ℝ)=q.a:=by unfold shiftedA;ring
 have T:shiftedD q j+(j:ℝ)=q.d:=by unfold shiftedD;ring
 have U:shiftedC q i j-(i:ℝ)-(j:ℝ)=q.c:=by unfold shiftedC;ring
 rw [S,T,U];ring

def termDomain(a c d:ℝ)(i j:ℕ):Prop:=1<a+i ∧ -1<c-i-j ∧ 1<d+j
theorem no_common_Ward_strip(a c d:ℝ)(H:a+c+d=2):
 ¬(termDomain a c d 0 0∧termDomain a c d 2 0∧termDomain a c d 0 2):=by
 rintro ⟨h0,h2,h02⟩
 unfold termDomain at *
 norm_num at *
 linarith [h0.1,h0.2.2,h2.2.1,H]

#print axioms actual_Ward_term
#print axioms no_common_Ward_strip
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Dynamical
