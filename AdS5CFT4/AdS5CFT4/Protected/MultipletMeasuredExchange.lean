import AdS5CFT4.Protected.MultipletLocalCompletion
import AdS5CFT4.Protected.GravitonNormalizedPole
import AdS5CFT4.Protected.RCurrentChannel
/-! # Direct-channel scalar, SO(6) current and Einstein exchange with measured coefficients
Use the same three physical external normalization conditions throughout:
scalar C₂₂₂ from Wick, the plane-normalized 15 R currents, and the actual
C_T. For finite rank these are matching conditions on bulk effective
couplings; they do not turn a classical D3 answer into an exact quantum IIB
answer. The R polarization may be arbitrary complex null polarization with
nonzero normalization pair. -/
noncomputable section
namespace AdS5CFT4.Protected.MultipletWard
open Real Witten Witten.Contact.Four.Mellin Witten.BFExchange Witten.VectorScale Witten.RCurrent
open Witten.Graviton StressWick
def measured (g κ L G:ℝ) (b:Strip) (a c e f:Y):ℂ:=
  (unitExchangePole g b.s:ℂ)* (channelTensor a c e f/(pol a c*pol e f)^2) +
  ((κ*BF.normC^2*spinPole b:ℝ):ℂ)* (rSum a c e f/(pol a c*pol e f)^2)+
  (unitPole L G b.s b.t:ℂ)
lemma scalar_coeff {n:ℕ} (hn:0<n) (g s:ℝ) (hs:1<s)
    (cal:(unitCubic g)^2=(measuredOPE n)^2):
    unitExchangePole g s=8/((n:ℝ)*(s-1)):=by
  have G:=(finite_colour_calibration hn g).1 cal
  unfold unitExchangePole barePole BF.normC;rw [G];have N:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  field_simp [N,Real.pi_ne_zero,(sub_pos.mpr hs).ne'] <;> ring
lemma einstein_coeff {n:ℕ} (hn:0<n) (L G s t:ℝ) (cal:CTkin L G (10*n/π^4)):
    unitPole L G s t=4/(3*(n:ℝ))*((t^2+(2-s-t)^2-t*(2-s-t))/(s-1)-s):=by
  rw [unitPole,factor_CT L G _ cal,stripped];have N:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have E:5/(π^6*(10*(n:ℝ)/π^4))*(8*π^2/3)=4/(3*n):=by field_simp [N,pi_ne_zero] <;> ring
  rw [←mul_assoc,E]
theorem matched_direct {n:ℕ} (hn:0<n) (g κ L G:ℝ) (hp:0<κ)
  (sc:(unitCubic g)^2=(measuredOPE n)^2) (vc:(6/π^2)/κ=freeCJ n) (tc:CTkin L G (10*n/π^4))
  (b:Strip) (hd:b.d=2) (hs:1<b.s) (a c e f:Y) (ok:pol a c*pol e f≠0):
    measured g κ L G b a c e f=
    channel (b.s:ℂ) (b.t:ℂ) (b.k:ℂ) 1 (sigma a c e f) (tau a c e f)/(n:ℂ):=by
  rw [measured,R_channel a c e f ok,normalized_spin hn hp vc a c e f ok b hs,scalar_coeff hn g b.s hs sc,einstein_coeff hn L G b.s b.t tc]
  have K:2-b.s-b.t=b.k:=by unfold Strip.k;rw [hd]
  rw [K];push_cast;unfold channel
  have N:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
  have Z:(b.s:ℂ)-1≠0:=by exact_mod_cast (sub_pos.mpr hs).ne'
  field_simp [N,Z] <;> ring
theorem finite_colour_CT (N:ℕ) (hn:0<N) (t:ℝ) (ht:t≠0):
    2*t^8*AdS5CFT4.Gauge.FreeWeyl.freeMultipletShear (AdS5CFT4.Gauge.Anomaly.adjointDim N) t=
      10*(AdS5CFT4.Gauge.Anomaly.adjointDim N:ℝ)/π^4:=by
  have H:(AdS5CFT4.Gauge.Anomaly.adjointDim N:ℝ)+1=(N:ℝ)^2:=by exact_mod_cast AdS5CFT4.Gauge.Anomaly.actual_adjoint_rank N hn
  rw [AdS5CFT4.Gauge.FreeWeyl.su_free_CT N hn t ht,←H];ring
end AdS5CFT4.Protected.MultipletWard
#print axioms AdS5CFT4.Protected.MultipletWard.matched_direct
#print axioms AdS5CFT4.Protected.MultipletWard.finite_colour_CT
