import AdS5CFT4.Protected.MultipletMeasuredExchange
import AdS5CFT4.SUSY.StrongIntegratedSeeds
/-! # Matching the actual superconformal Mellin shift to the independently integrated seed
The identity of seed functions carries the 8/c normalization. No individual
exchange integral is continued through a pole by this computation. -/
noncomputable section
namespace AdS5CFT4.Protected.MultipletWard
open Real MeasureTheory Witten.Contact.Four Witten.Contact.Four.Mellin
def positiveMoment (s t:ℝ) (H:Pair→ℝ) := ∫ uv:Pair,uv.1^(s-1)*uv.2^(t-1)*H uv ∂pairs
theorem positive_shift (s t:ℝ) (i j:ℕ) (H:Pair→ℝ) :
    positiveMoment s t (fun uv=>uv.1^i*uv.2^j*H uv)=positiveMoment (s+i) (t+j) H:=by
  apply integral_congr_ae
  filter_upwards [uv_positive] with uv h
  rw [show s+(i:ℝ)-1=(s-1)+i by ring,show t+(j:ℝ)-1=(t-1)+j by ring,
    rpow_add h.1,rpow_add h.2,rpow_natCast,rpow_natCast];ring
theorem normalized_seed (s t:ℂ):
    seed s t=8*AdS5CFT4.SUSY.StrongIntegrated.sg (2-s) (2-t) (s+t-2):=by
  unfold seed AdS5CFT4.SUSY.StrongIntegrated.sg
  rw [show 2*(2-s)-2=2*(1-s) by ring,show 2*(2-t)-2=2*(1-t) by ring,show 2*(s+t-2)-2=2*(s+t-3) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev];ring_nf
theorem physical_normalization (n s t:ℂ):
    4/n*seed s t=8/(n/4)*AdS5CFT4.SUSY.StrongIntegrated.sg (2-s) (2-t) (s+t-2):=by
  rw [normalized_seed];simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring
theorem total_from_seed (s t k S T:ℂ) (st:s+t+k=2) (hs:s≠0) (ht:t≠0) (hk:k≠0)
    (ps:s+1≠0) (pt:t+1≠0) (pk:k+1≠0) (rs:s≠1) (rt:t≠1) (rk:k≠1):
    rationalWard s t S T=exchanges s t k S T+localTerm s t k S T:=by
  rw [reduce s t k S T st hs ht hk ps pt pk,exchange_plus_local s t k S T st rs rt rk]
end AdS5CFT4.Protected.MultipletWard
#print axioms AdS5CFT4.Protected.MultipletWard.positive_shift
#print axioms AdS5CFT4.Protected.MultipletWard.physical_normalization
#print axioms AdS5CFT4.Protected.MultipletWard.total_from_seed
