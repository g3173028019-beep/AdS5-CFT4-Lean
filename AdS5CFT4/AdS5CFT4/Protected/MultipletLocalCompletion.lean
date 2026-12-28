import AdS5CFT4.Protected.MultipletWardSymbol
/-! # What the actual three exchange diagrams leave for the Ward-complete tree amplitude
All R-polarization coefficients are polynomial, so the crossed formulas
remain valid if σ or τ vanishes. The rational continuation is explicit:
the three distinct exchange channels do not have a shared positive real
convergence strip. Contact interactions are not inferred uniquely as
ten-dimensional vertices from the existence of this five-dimensional solution. -/
noncomputable section
namespace AdS5CFT4.Protected.MultipletWard
open Real Filter
def channel {K:Type*} [Field K] (s t k O X Y:K):=
  (4*(X+Y)-4/3*O+4*(X-Y)*(t-k))/(s-1)+(4/3)*O*((t^2+k^2-t*k)/(s-1)-s)
def exchanges {K:Type*} [Field K] (s t k S T:K):=
  channel s t k 1 S T+channel t s k (T^2) (S*T) T+channel k t s (S^2) S (S*T)
def localTerm {K:Type*} [Field K] (s t k S T:K):=
  4*(1+S^2+T^2)-8*((s+1)*S*T+(t+1)*S+(k+1)*T)
theorem crossed_T {K:Type*} [Field K] (s t k S T:K) (h:T≠0):
  T^2*channel t s k 1 (S/T) (1/T)=channel t s k (T^2) (S*T) T:=by
  unfold channel;simp only [div_eq_mul_inv];field_simp [h] <;> ring
theorem crossed_K {K:Type*} [Field K] (s t k S T:K) (h:S≠0):
  S^2*channel k t s 1 (1/S) (T/S)=channel k t s (S^2) S (S*T):=by
  unfold channel;simp only [div_eq_mul_inv];field_simp [h] <;> ring
theorem exchange_plus_local {K:Type*} [Field K] [CharZero K] (s t k S T:K)
    (st:s+t+k=2) (hs:s≠1) (ht:t≠1) (hk:k≠1):
    exchanges s t k S T+localTerm s t k S T=simplified s t k S T:=by
  have a:s-1≠0:=sub_ne_zero.mpr hs;have b:t-1≠0:=sub_ne_zero.mpr ht;have c:k-1≠0:=sub_ne_zero.mpr hk
  have E:k=2-s-t:=by linear_combination st
  unfold exchanges channel localTerm simplified six
  rw [show 1-s= -(s-1) by ring,show 1-t= -(t-1) by ring,show 1-k= -(k-1) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_neg];field_simp [a,b,c]
  rw [E];ring
theorem unique_contact {K:Type*} [Field K] [CharZero K] (s t k S T C:K) (st:s+t+k=2)
    (hs:s≠1) (ht:t≠1) (hk:k≠1):
    exchanges s t k S T+C=simplified s t k S T ↔ C=localTerm s t k S T:=by
  rw [←exchange_plus_local _ _ _ _ _ st hs ht hk,add_right_inj]
theorem no_shared_positive_strip {s t k:ℝ} (st:s+t+k=2):
    ¬(1<s ∧ 1<t ∧ 1<k):=by rintro ⟨a,b,c⟩;linarith
end AdS5CFT4.Protected.MultipletWard
#print axioms AdS5CFT4.Protected.MultipletWard.exchange_plus_local
#print axioms AdS5CFT4.Protected.MultipletWard.no_shared_positive_strip
