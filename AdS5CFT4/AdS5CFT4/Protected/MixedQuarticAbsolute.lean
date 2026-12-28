import AdS5CFT4.Protected.MixedQuarticMellin
import AdS5CFT4.Protected.MixedEqualPairSpinResidue
import AdS5CFT4.Protected.ChiralTreeNormalization

/-! Absolute normalization of the already audited 22pp quartic
vertex in the variables of Uruchurtu arXiv:0811.2320. Source Eq.(25)-(28)
specify the rescaled scalar kinetic coefficient A/4 with
A=L³/(16πG₅)=N²/(8π²), not A/2. The independently measured
BF and ordinary scalar Dirichlet source/response factors are
retained. The generating functional is W=−S_E, accounting for
the relative sign of the quartic vs exchange. This is not an
independent derivation of the original ten-dimensional rescaling. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22.Quartic
open Real MeasureTheory Filter
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open AdS5CFT4.Protected.ChiralKK
open AdS5CFT4.Protected.Witten.MixedExchange (charge charge_gt)
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal

def actionPrefactor(N:ℕ):ℝ:=prefactor N*π^3
lemma actual_prefactor(N:ℕ):actionPrefactor N=(N:ℝ)^2/(8*π^2):=by
 unfold actionPrefactor prefactor;field_simp [pi_ne_zero]
def rescaledResponse(N k:ℕ):ℝ:=actionPrefactor N/2*response k
def vertexFactor(N n:ℕ):ℝ:= -actionPrefactor N*(source 2)^2*(source (charge n))^2/
 (rescaledResponse N 2*rescaledResponse N (charge n))

theorem absolute_factor(N n:ℕ)(hN:0<N):
 vertexFactor N n= -8*((charge n:ℝ)-1)/(π^2*(N:ℝ)^2):=by
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 have hP:actionPrefactor N≠0:=by rw [actual_prefactor];exact div_ne_zero (pow_ne_zero _ H) (by positivity)
 have hp:2≤charge n:=by unfold charge;omega
 have r2:response 2≠0:=by rw [leg_response (by decide:2≤(2:ℕ))];exact (div_pos (by positivity [positive_source (by decide:2≤(2:ℕ))]) (by norm_num)).ne'
 have rp:response (charge n)≠0:=by rw [leg_response hp];positivity [charge_gt n,positive_source hp]
 unfold vertexFactor rescaledResponse
 calc _= (-4/actionPrefactor N)*spinExternal n:=by unfold spinExternal;field_simp [hP,r2,rp] <;>ring
      _=_:=by rw [actual_prefactor,spin_external];field_simp [H,pi_ne_zero] <;>ring

def unitContactProfile(N n:ℕ)(r:Coefficients)(U V:ℝ):ℝ:=vertexFactor N n*fullProfile n r (w n) U V
theorem physical_contact_transform(N n:ℕ)(hN:0<N)(r:Coefficients)(q:Strip)(hp:q.p=(charge n:ℝ)):
 Integrable (Mixed.weighted (physicalStrip q) (unitContactProfile N n r)) pairs ∧
 (∫uv,Mixed.weighted (physicalStrip q) (unitContactProfile N n r) uv ∂pairs)=
 gammaSix (physicalStrip q)*(-8*((charge n:ℝ)-1)/(π^2*(N:ℝ)^2))*contactAmplitude n r q:=by
 have hq:q.p=AdS5CFT4.Protected.Witten.Graviton.MixedTensor.pval n:=by rw [hp];unfold charge;push_cast;rfl
 have H:=measured_contact n r q hq
 have E(uv:Pair):Mixed.weighted (physicalStrip q) (unitContactProfile N n r) uv=
   vertexFactor N n*Mixed.weighted (physicalStrip q) (fullProfile n r (w n)) uv:=by
   unfold Mixed.weighted unitContactProfile;ring
 constructor
 · exact (H.1.const_mul _).congr (Eventually.of_forall fun uv=>(E uv).symm)
 · simp_rw [E];rw [integral_const_mul,H.2,absolute_factor N n hN];ring
#print axioms actual_prefactor
#print axioms absolute_factor
#print axioms physical_contact_transform
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22.Quartic
