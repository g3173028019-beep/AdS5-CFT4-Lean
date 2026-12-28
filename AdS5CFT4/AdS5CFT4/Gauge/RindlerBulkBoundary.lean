import AdS5CFT4.Gauge.RindlerUVLimit
/-! Actual selected bare massless bulk-to-boundary two-end limit.
The source-normalized H5 Green from the original geometry converges,
at common radial cutoff, to the Δ=4 primary kernel in the whole
open KMS strip with its exact bare Green coefficient. This is not
the full interacting SYM operator normalization (rather than
adding an implicit extrapolate dictionary). -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set Filter
open scoped Topology
theorem primary_four {h:ℝ}{z:ℂ}(H:chord h z≠0):primary 4 h z=(chord h z)⁻¹^4:=by
  unfold primary
  norm_num only [Complex.ofReal_ofNat]
  rw [show -(4:ℂ)*Complex.log (chord h z)= -((4:ℂ)*Complex.log (chord h z)) by ring,
    Complex.exp_neg,show (4:ℂ)=((4:ℕ):ℂ) by norm_num,Complex.exp_natCast_mul,Complex.exp_log H,inv_pow]
theorem scaled_rational_limit {a s:ℝ→ℂ}{V K:ℂ}
    (A:Tendsto (fun r=>a r*s r) atTop (𝓝 V))(B:Tendsto s atTop (𝓝 0))(K0:K≠0):
    Tendsto (fun r=>(a r)^4*(s r)^4*(3-(s r)^2)/(K*(1-(s r)^2)^3)) atTop (𝓝 (V^4*3/K)):=by
  have B2:Tendsto (fun r=>(s r)^2) atTop (𝓝 0):=by simpa only [zero_pow (by decide:2≠0)] using B.pow 2
  have N:Tendsto (fun r=>(a r*s r)^4*(3-(s r)^2)) atTop (𝓝 (V^4*3)):=by
    simpa only [sub_zero] using (A.pow 4).mul ((tendsto_const_nhds (x:=(3:ℂ))).sub B2)
  have Q:Tendsto (fun r=>K*(1-(s r)^2)^3) atTop (𝓝 K):=by
    simpa only [sub_zero,one_pow,mul_one] using (((tendsto_const_nhds (x:=(1:ℂ))).sub B2).pow 3).const_mul K
  apply (N.div Q K0).congr'
  filter_upwards with r
  change (a r*s r)^4*(3-(s r)^2)/(K*(1-(s r)^2)^3)=_
  rw [mul_pow]
theorem genuine_bulk_boundary {L h:ℝ}(lp:0<L)(H:1≤h){z:ℂ}(Z:z∈strip):
    Tendsto (fun r=>(uvScale L r:ℂ)^4*thermalGreen L r r h z) atTop
      (𝓝 ((3/(32*(Real.pi:ℂ)^2*(L:ℂ)^3))*primary 4 h z)):=by
  let C:=chord h z
  have cz:C≠0:=Complex.slitPlane_ne_zero (chord_slit H Z)
  let K:ℂ:=2*(Real.pi:ℂ)^2*(L:ℂ)^3
  have K0:K≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr lp.ne'))
  have E:((2*C)⁻¹)^4*3/K=(3/(32*(Real.pi:ℂ)^2*(L:ℂ)^3))*primary 4 h z:=by
    rw [primary_four cz]
    unfold K
    simp only [mul_inv_rev,div_eq_mul_inv,mul_pow,inv_pow]
    norm_num
    ring
  have T:=scaled_rational_limit (small_scaled_limit lp H Z) (small_root_UV_zero lp H Z) K0
  change Tendsto _ atTop (𝓝 (((2*C)⁻¹)^4*3/K)) at T
  rw [E] at T
  apply T.congr'
  filter_upwards with r
  unfold thermalGreen continuedGreen K
  simp only [div_eq_mul_inv]
  ring
theorem UV_KMS_reflection {L h:ℝ}(lp:0<L)(H:1≤h){z:ℂ}(Z:z∈strip):
    Tendsto (fun r=>(uvScale L r:ℂ)^4*thermalGreen L r r h (-z-period)) atTop
      (𝓝 ((3/(32*(Real.pi:ℂ)^2*(L:ℂ)^3))*primary 4 h z)):=by
  have T:=genuine_bulk_boundary lp H (strip_reversal Z)
  have E:primary 4 h (-z-period)=primary 4 h z:=(interior_order_exchange 4 h Z).2
  rwa [E] at T
#print axioms genuine_bulk_boundary
#print axioms UV_KMS_reflection
end AdS5CFT4.Gauge.Rindler
