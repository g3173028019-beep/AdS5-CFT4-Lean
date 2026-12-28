import AdS5CFT4.Gauge.ShearSpectralVacuum
import AdS5CFT4.Protected.BoundaryPhotonMode
/-! Genuine vector vacuum modes for the thermal spatial OPE variation.
The independently measured source profile is qz K₁(qz), not the
spin-two x²K₂/2 solution. Reuse the old dimension-free integral
Schläfli and adjacent-order formulas. Prove literal equality to the
already kernel-checked independent Maxwell Schwinger profile. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentOPE
open AdS4CFT3.DistantDiskFLM.DiracBessel Real MeasureTheory Filter Set
open AdS5CFT4.Protected.BoundaryPhoton
open scoped Topology

def P(x:ℝ):ℝ:=x*bessel 1 x
def Q(x:ℝ):ℝ:=x^2*bessel 0 x

theorem pq_jet {x:ℝ}(hx:0<x):
    HasDerivAt P (-Q x/x) x ∧
    HasDerivAt Q (2*Q x/x-x*P x) x:=by
  constructor
  · unfold P Q
    apply ((hasDerivAt_id' x).mul (lower_order_derivative hx 1)).congr_deriv
    norm_num;field_simp [hx.ne'] <;>ring
  · unfold P Q
    apply ((hasDerivAt_pow 2 x).mul (upper_order_derivative hx 0)).congr_deriv
    norm_num;field_simp [hx.ne'] <;>ring

theorem K0_le_K1 {x:ℝ}(hx:0<x):bessel 0 x≤bessel 1 x:=by
  unfold bessel
  apply integral_mono_ae (kernel_integrable hx 0) (kernel_integrable hx 1)
  filter_upwards with t
  unfold integrand
  simp only [zero_mul,cosh_zero,one_mul]
  exact mul_le_mul_of_nonneg_left (one_le_cosh t) (exp_pos _).le

theorem UV_P:Tendsto P (𝓝[>] (0:ℝ)) (𝓝 1):=by
  unfold P
  simpa [Gamma_one] using UV_coefficient (ν:=1) (by norm_num)
theorem UV_Q:Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have T:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=T.mul UV_P
  simp only [zero_mul] at A
  apply squeeze_zero_norm' _ A
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  unfold Q P
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg x) (bessel_positive hx 0).le)]
  calc _≤x^2*bessel 1 x:=mul_le_mul_of_nonneg_left (K0_le_K1 hx) (sq_nonneg x)
       _=x*(x*bessel 1 x):=by ring

theorem IR_P(n:ℕ):Tendsto (fun x=>x^n*P x) atTop (𝓝 0):=by
  apply (ShearSpectral.IR_K (n+1) 1).congr
  intro x;unfold P;rw [pow_succ];ring
theorem IR_Q(n:ℕ):Tendsto (fun x=>x^n*Q x) atTop (𝓝 0):=by
  apply (ShearSpectral.IR_K (n+2) 0).congr
  intro x;unfold Q;rw [pow_add];ring

/-- Match old real integral K₁ to the independent Maxwell UV source
without fitting its normalization. -/
theorem profile_matches {q z:ℝ}(hq:0<q)(hz:0<z):
    profile q z=P (q*z):=by
  have E:=schlafli (mul_pos hq hz) 1
  norm_num [regularEuler,Real.rpow_zero,Real.rpow_one] at E
  unfold P profile moment arg
  rw [E]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  unfold density
  norm_num [Real.rpow_zero]
  field_simp [show u≠0 from hu.ne'] <;>ring

theorem slope_matches {q z:ℝ}(hq:0<q)(hz:0<z):
    slope q z= -q^2*z*bessel 0 (q*z):=by
  have D:HasDerivAt (fun t:ℝ=>P (q*t)) (-Q (q*z)/(q*z)*q) z:=
    ((pq_jet (mul_pos hq hz)).1).comp z (by simpa using (hasDerivAt_id' z).const_mul q)
  have E:profile q=ᶠ[𝓝 z] fun t=>P (q*t):=by
    filter_upwards [eventually_gt_nhds hz] with t ht
    exact profile_matches hq ht
  rw [←(actual_profile_jet hq hz).deriv,E.deriv_eq,D.deriv]
  unfold Q;field_simp [hq.ne',hz.ne'] <;>ring
#print axioms pq_jet
#print axioms UV_P
#print axioms UV_Q
#print axioms profile_matches
#print axioms slope_matches
end AdS5CFT4.Gauge.RCurrentOPE
