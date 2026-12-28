import AdS5CFT4.Localization.SymmetricSlopeLimit
import AdS5CFT4.Localization.SymmetricD3
/-! # True Symᵏ SU(N) Wilson coupling response and the classical D3 circle
At fixed positive κ and k/N→0, the actual measured symmetric
representation has the independently established large-rank log
rate. The exact centered multiset pushforward makes its normalized
log convex in κ. Its derivative tends to the derivative of the
actual flux-balanced D3 action. The charge-normalized derivative κ∂κ(log W/N)/(4π²) tends to
κ√(1+κ²)/π² in this dilute/high-coupling window. Interpretation via
the standard half-BPS Ward identity and the separate λ-chain
wrapper are outside this module. No claim is
made at fixed coupling and nonzero filling, nor about full D3
quantum fluctuations.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SymmetricD3Slope
open SymmetricCharacter SymmetricMeasuredResponse SymmetricSlopeLimit
open WilsonD3 HighWinding
open CanonicalObservable (filling)

def bAtCharge(N k:ℕ)(q:ℝ):ℝ:=4*(N:ℝ)*q/k
theorem exact_charge {N k:ℕ}(N0:0<N)(K:0<k)(q:ℝ):kappa N k (bAtCharge N k q)=q:=by
  unfold kappa bAtCharge
  field_simp [show (N:ℝ)≠0 by positivity,show (k:ℝ)≠0 by positivity]

theorem scale_at_charge {N k:ℕ}(N0:0<N)(K:0<k)(q:ℝ):
    bAtCharge N k q/(2*sqrt N)=q*sourceScale N k:=by
  have P:0<(N:ℝ):=by positivity
  unfold bAtCharge sourceScale
  field_simp [show (k:ℝ)≠0 by positivity,(sqrt_pos.2 P).ne']
  rw [sq_sqrt P.le]
  ring

theorem charge_source {N k:ℕ}(N0:0<N)(K:0<k)(b:ℝ):
    kappa N k b*sourceScale N k=b/(2*sqrt N):=by
  have P:0<(N:ℝ):=by positivity
  unfold kappa sourceScale
  field_simp [P.ne',show (k:ℝ)≠0 by positivity,(sqrt_pos.2 P).ne']
  rw [sq_sqrt P.le]
  ring

theorem rate_limit (k:ℕ→ℕ)(K:∀ᶠN in atTop,0<k N)
    (fill0:Tendsto (fun N ↦filling N (k N)) atTop (𝓝 0))
    {q:ℝ}(Q:0<q):
    Tendsto (fun N ↦rate N (k N) q) atTop (𝓝 (density q)):=by
  have C:Tendsto (fun N ↦kappa N (k N) (bAtCharge N (k N) q)) atTop (𝓝 q):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ),K] with N N0 K0
    exact (exact_charge N0 K0 q).symm
  have L:=symmetric_window Q k (fun N ↦bAtCharge N (k N) q) C fill0
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),K] with N N0 K0
  rw [rate_actual N0,scale_at_charge N0 K0]

theorem density_D(q:ℝ):HasDerivAt density (4*sqrt (1+q^2)) q:=by
  have P:0<1+q^2:=by positivity
  have S:=(((hasDerivAt_id' q).pow 2).const_add 1).sqrt P.ne'
  have H:=((((hasDerivAt_id' q).mul S).add (hasDerivAt_arsinh q)).const_mul 2)
  apply H.congr_deriv
  simp only [id_eq,Pi.add_apply,Pi.pow_apply,one_mul]
  field_simp [(sqrt_pos.2 P).ne']
  rw [sq_sqrt P.le]
  norm_num
  ring

theorem bulk_energy_eq {q:ℝ}(Q:0<q):4*energy (arsinh q) q=density q:=by
  have H:=saddle_energy (arsinh_pos_iff.mpr Q).le
  rw [sinh_arsinh,cosh_arsinh] at H
  unfold density
  rw [H]
  ring

theorem bulk_energy_D {q:ℝ}(Q:0<q):
    HasDerivAt (fun x ↦4*energy (arsinh x) x) (4*sqrt (1+q^2)) q:=by
  apply (density_D q).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds Q] with x X
  exact bulk_energy_eq X

theorem derivative_limit (k:ℕ→ℕ)(K:∀ᶠN in atTop,0<k N)
    (fill0:Tendsto (fun N ↦filling N (k N)) atTop (𝓝 0))
    {q:ℝ}(Q:0<q):
    Tendsto (fun N ↦deriv (rate N (k N)) q) atTop (𝓝 (4*sqrt (1+q^2))):=
  actual_derivative k density Q (fun _ X ↦rate_limit k K fill0 X) (density_D q)

def chargeResponse(N k:ℕ)(q:ℝ):ℝ:=q*deriv (rate N k) q/(4*π^2)
theorem charge_response_limit (k:ℕ→ℕ)(K:∀ᶠN in atTop,0<k N)
    (fill0:Tendsto (fun N ↦filling N (k N)) atTop (𝓝 0))
    {q:ℝ}(Q:0<q):
    Tendsto (fun N ↦chargeResponse N (k N) q) atTop (𝓝 (q*sqrt (1+q^2)/π^2)):=by
  have H:=((derivative_limit k K fill0 Q).const_mul q).div_const (4*π^2)
  have E:q*(4*sqrt (1+q^2))/(4*π^2)=q*sqrt (1+q^2)/π^2:=by ring
  rw [E] at H
  exact H

#print axioms rate_limit
#print axioms bulk_energy_D
#print axioms derivative_limit
#print axioms charge_response_limit
end AdS5CFT4.Localization.SymmetricD3Slope
