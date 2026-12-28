import AdS5CFT4.Localization.SymmetricCouplingChain
import AdS5CFT4.Localization.SymmetricD3Slope
/-! # True Symᵏ SU(N) Wilson coupling response and the classical D3 circle
At fixed positive κ and k/N→0, the actual measured symmetric
representation has the independently established large-rank log
rate. The exact centered multiset pushforward makes its normalized
log convex in κ. Its derivative tends to the derivative of the
actual flux-balanced D3 action. Chain differentiation of λ at
fixed integer N,k gives B/N=κ√(1+κ²)/π² in this dilute/high-coupling
window. The standard half-BPS Ward identity identifying B and the
displacement coefficient is separate physical input. No claim is
made at fixed coupling and nonzero filling, nor about full D3
quantum fluctuations.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SymmetricD3Response
open SymmetricCharacter SymmetricMeasuredResponse SymmetricSlopeLimit
open WilsonD3 HighWinding
open CanonicalObservable (filling)
open SymmetricD3Slope

def loop(N k:ℕ)(lam:ℝ):ℝ:=wilsonSym N k (sqrt lam/(2*sqrt N))
def response(N k:ℕ)(lam:ℝ):ℝ:=
  lam/(2*π^2)*deriv (fun l ↦log (loop N k l)) lam

theorem exact_log {N k:ℕ}(N0:0<N)(K:0<k)(lam:ℝ):
    log (loop N k lam)=(N:ℝ)*rate N k (kappa N k (sqrt lam)):=by
  rw [rate_actual N0,charge_source N0 K]
  unfold loop
  field_simp [show (N:ℝ)≠0 by positivity]

theorem physical_log_D {N k:ℕ}(N0:0<N)(K:0<k){b:ℝ}(B:0<b):
    HasDerivAt (fun lam ↦log (loop N k lam))
      ((N:ℝ)*deriv (rate N k) (kappa N k b)*((k:ℝ)/(8*N*b))) (b^2):=by
  let a:ℝ:=(k:ℝ)/(4*N)
  have F:(fun lam ↦log (loop N k lam))=(fun lam ↦(N:ℝ)*rate N k (a*sqrt lam)):=by
    funext lam
    rw [exact_log N0 K]
    have E:kappa N k (sqrt lam)=a*sqrt lam:=by unfold kappa a;ring
    rw [E]
  rw [F]
  have D:HasDerivAt (rate N k) (deriv (rate N k) (kappa N k b)) (a*b):=by
    rw [show a*b=kappa N k b by unfold a kappa;ring]
    exact (rate_diff N k _).hasDerivAt
  have H:=SymmetricCouplingChain.scaled_sqrt (n:=(N:ℝ)) D B
  have E:a/(2*b)=(k:ℝ)/(8*N*b):=by unfold a;ring
  rwa [E] at H

theorem physical_response {N k:ℕ}(N0:0<N)(K:0<k){b:ℝ}(B:0<b):
    response N k (b^2)/N=kappa N k b*deriv (rate N k) (kappa N k b)/(4*π^2):=by
  unfold response
  rw [(physical_log_D N0 K B).deriv]
  unfold kappa
  field_simp [show (N:ℝ)≠0 by positivity,B.ne',pi_ne_zero] <;>ring

theorem true_d3_response (k:ℕ→ℕ)(K:∀ᶠN in atTop,0<k N)
    (fill0:Tendsto (fun N ↦filling N (k N)) atTop (𝓝 0))
    {q:ℝ}(Q:0<q):
    Tendsto (fun N ↦response N (k N) ((bAtCharge N (k N) q)^2)/N) atTop
      (𝓝 (q*sqrt (1+q^2)/π^2)):=by
  have H:=((derivative_limit k K fill0 Q).const_mul q).div_const (4*π^2)
  have E:q*(4*sqrt (1+q^2))/(4*π^2)=q*sqrt (1+q^2)/π^2:=by ring
  rw [E] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),K] with N N0 K0
  have B:0<bAtCharge N (k N) q:=by unfold bAtCharge;positivity
  rw [physical_response N0 K0 B,exact_charge N0 K0]

#print axioms true_d3_response
end AdS5CFT4.Localization.SymmetricD3Response
