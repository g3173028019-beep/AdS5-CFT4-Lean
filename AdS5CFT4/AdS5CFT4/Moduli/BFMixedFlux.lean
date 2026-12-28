import AdS5CFT4.Moduli.BFMixedGeometry
/-! Boundary Green/symplectic form of two actual BF regular solutions.
Use the independent finite log-flux error estimate to control the log
times derivative-remainder terms. With common mixed relation, the
renormalized UV symplectic flux vanishes, as required of that chosen
boundary condition. No assertion of a full self-adjoint extension. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFMixed
open Real Filter Set
open scoped Topology

def radialFlux(L p q z:ℝ):ℝ:=kgWeight L z*(BFmode p z*deriv (BFmode q) z-BFmode q z*deriv (BFmode p) z)

def fluxError(p z:ℝ):ℝ:=p*z*Kmoment 1 (p*z)-1

theorem fluxErr_bound {p z:ℝ}(pp:0<p)(zp:0<z):|fluxError p z|≤3*p*z/2:=by
  have h:=actual_flux_error (mul_pos pp zp)
  have e:|exp (-(p*z)/2)-1|≤p*z/2:=by
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg pp.le zp.le)) (by norm_num))))]
    linarith [Real.add_one_le_exp (-(p*z)/2)]
  unfold fluxError
  calc |p*z*Kmoment 1 (p*z)-1|=|(p*z*Kmoment 1 (p*z)-exp (-(p*z)/2))+(exp (-(p*z)/2)-1)|:=by congr 1;ring
    _≤_:= (abs_add_le _ _).trans (by linarith)

theorem error_log_product_limit {p q:ℝ}(pp:0<p)(qp:0<q):
    Tendsto (fun z=>K0 (p*z)*fluxError q z) (𝓝[>] 0) (𝓝 0):=by
  have k:=UV_weighted_K0.comp (radial_scale_tendsto pp)
  have h:Tendsto (fun z=>z*K0 (p*z)) (𝓝[>] 0) (𝓝 0):=by
    have k':=k.div_const p
    rw [zero_div] at k'
    apply k'.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Function.comp_apply]
    field_simp [pp.ne']
  have b:=((h.norm).const_mul (3*q/2))
  have b' : Tendsto (fun z=>3*q/2*‖z*K0 (p*z)‖) (𝓝[>] 0) (𝓝 0):=by simpa using b
  apply squeeze_zero_norm' _ b'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (mem_Ioi.mp hz)]
  have e:=fluxErr_bound qp (mem_Ioi.mp hz)
  exact (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans_eq (by ring)

theorem exact_radial_flux {L p q z:ℝ}(lp:0<L)(pp:0<p)(qp:0<q)(zp:0<z):
    radialFlux L p q z=L^3*(K0 (q*z)-K0 (p*z)+K0 (q*z)*fluxError p z-K0 (p*z)*fluxError q z):=by
  unfold radialFlux
  rw [actual_KG_weight lp zp,(radial_mode_first pp zp).deriv,(radial_mode_first qp zp).deriv]
  unfold BFmode fluxError
  field_simp [zp.ne']
  <;>ring

theorem actual_boundary_flux {L p q μ:ℝ}(lp:0<L)(pp:0<p)(qp:0<q)(mp:0<μ):
    Tendsto (radialFlux L p q) (𝓝[>] 0) (𝓝 (L^3*(responseCoefficient q μ-responseCoefficient p μ))):=by
  have d:Tendsto (fun z=>K0 (q*z)-K0 (p*z)) (𝓝[>] 0) (𝓝 (responseCoefficient q μ-responseCoefficient p μ)):=by
    apply ((measured_response qp mp).sub (measured_response pp mp)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold responseRead BFmode
    field_simp [(mem_Ioi.mp hz).ne']
    <;>ring
  have a:=error_log_product_limit qp pp
  have b:=error_log_product_limit pp qp
  have h:=((d.add a).sub b).const_mul (L^3)
  simp only [add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (exact_radial_flux lp pp qp hz).symm

theorem common_mixed_flux_zero {L p q μ κ:ℝ}(lp:0<L)(pp:0<p)(qp:0<q)(mp:0<μ)
    (hp:mixedCondition p μ κ)(hq:mixedCondition q μ κ):
    Tendsto (radialFlux L p q) (𝓝[>] 0) (𝓝 0):=by
  have ph:responseCoefficient p μ=κ:=tendsto_nhds_unique (measured_response pp mp) hp.2
  have qh:responseCoefficient q μ=κ:=tendsto_nhds_unique (measured_response qp mp) hq.2
  simpa [ph,qh] using actual_boundary_flux lp pp qp mp
#print axioms actual_boundary_flux
#print axioms common_mixed_flux_zero
end AdS5CFT4.Moduli.BFMixed
