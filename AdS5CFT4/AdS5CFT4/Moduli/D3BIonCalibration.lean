import AdS5CFT4.Moduli.D3BIonRadialDBI
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The radial scalar dyonic BIon calibration cancels every positive
D3 warp factor. At fixed radial magnetic and electric fluxes, arbitrary
regular radial profiles obey the same endpoint energy lower bound; the
explicit spike saturates whenever the corresponding endpoints are used. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon
open Real Set MeasureTheory
open scoped Interval

def chargeNorm(b d:ℝ):ℝ:=sqrt (b^2+d^2)
theorem chargeNorm_sq (b d:ℝ):chargeNorm b d^2=b^2+d^2:=sq_sqrt (by positivity)
theorem chargeNorm_nonneg (b d:ℝ):0≤chargeNorm b d:=sqrt_nonneg _
theorem actual_BPS_sqrt {h:ℝ}(hp:0<h)(p b d:ℝ):
    1+h*(abs p)*chargeNorm b d≤sqrt (spatial h p)*sqrt (total h b d):=by
  have q:=chargeNorm_nonneg b d
  have P:0≤1+h*(abs p)*chargeNorm b d:=by positivity
  have R:0≤sqrt (spatial h p)*sqrt (total h b d):=by positivity
  apply (sq_le_sq₀ P R).mp
  rw [mul_pow,sq_sqrt (spatial_pos hp p).le,sq_sqrt (total_pos hp b d).le]
  have eq:spatial h p*total h b d-(1+h*(abs p)*chargeNorm b d)^2=
      h*((abs p)-chargeNorm b d)^2:=by
    unfold spatial total
    rw [←chargeNorm_sq b d,←sq_abs p]
    ring
  have n:0≤h*((abs p)-chargeNorm b d)^2:=by positivity
  linarith
theorem BPS_bound {h T:ℝ}(hp:0<h)(tp:0<T)(p b d:ℝ):
    T*(abs p)*chargeNorm b d≤energy T h p b d:=by
  have a:=actual_BPS_sqrt hp p b d
  have h:=mul_le_mul_of_nonneg_left (sub_le_sub_right a 1) (show 0≤T/h by positivity)
  unfold energy
  convert h using 1
  field_simp [hp.ne'];ring

theorem BPS_saturated {h:ℝ}(hp:0<h)(T p b d:ℝ)(bps:(abs p)=chargeNorm b d):
    energy T h p b d=T*(abs p)*chargeNorm b d:=by
  have u:spatial h p=total h b d:=by
    unfold spatial total
    rw [←chargeNorm_sq b d,←bps,sq_abs]
  unfold energy
  rw [u,←pow_two, sq_sqrt (total_pos hp b d).le]
  unfold total
  rw [←chargeNorm_sq b d,←bps]
  field_simp [hp.ne'];ring

def fluxField(a r:ℝ):ℝ:=a/r^2
def spike(Q Xinf r:ℝ):ℝ:=Xinf-Q/r
def radialEnergy(T r h p b d:ℝ):ℝ:=4*π*r^2*energy T h p b d
def measuredFlux(r F:ℝ):ℝ:=∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,r^2*sin θ*F
theorem measuredFlux_actual(r F:ℝ):measuredFlux r F=4*π*r^2*F:=by
  unfold measuredFlux
  have e:(∫θ in (0:ℝ)..π,r^2*sin θ*F)=r^2*F*(∫θ in (0:ℝ)..π,sin θ):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  rw [e,integral_sin,cos_pi,cos_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

theorem radial_flux_conservation {r:ℝ}(rp:0<r)(a:ℝ):
    measuredFlux r (fluxField a r)=4*π*a∧
    HasDerivAt (fun s:ℝ=>s^2*fluxField a s) 0 r:=by
  constructor
  · rw [measuredFlux_actual];unfold fluxField;field_simp [rp.ne']
  · have e:(fun s:ℝ=>s^2*fluxField a s)=ᶠ[nhds r] (fun _=>a):=by
      filter_upwards [Ioi_mem_nhds rp] with s hs
      unfold fluxField
      field_simp [(show 0<s from hs).ne']
    exact (hasDerivAt_const r a).congr_of_eventuallyEq e

theorem chargeNorm_flux {r:ℝ}(rp:0<r)(b d:ℝ):
    chargeNorm (fluxField b r) (fluxField d r)=chargeNorm b d/r^2:=by
  unfold chargeNorm fluxField
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  simp only [div_pow,sq_sqrt (show 0≤b^2+d^2 by positivity)]
  field_simp [rp.ne']
theorem spike_jet {r:ℝ}(rp:0<r)(Q Xinf:ℝ):
    HasDerivAt (spike Q Xinf) (Q/r^2) r:=by
  apply (((hasDerivAt_const r Q).div (hasDerivAt_id r) rp.ne').const_sub Xinf).congr_deriv
  simp only [id_eq];ring
theorem true_spike_density {r h:ℝ}(rp:0<r)(hp:0<h)(T b d:ℝ):
    radialEnergy T r h (deriv (spike (chargeNorm b d) 0) r) (fluxField b r) (fluxField d r)=
      4*π*T*(chargeNorm b d)^2/r^2:=by
  rw [(spike_jet rp _ _).deriv]
  unfold radialEnergy
  have ep:abs (chargeNorm b d/r^2)=chargeNorm (fluxField b r) (fluxField d r):=by
    rw [chargeNorm_flux rp,abs_of_nonneg (by positivity [chargeNorm_nonneg b d])]
  rw [BPS_saturated hp T _ _ _ ep,chargeNorm_flux rp,abs_of_nonneg (by positivity [chargeNorm_nonneg b d])]
  field_simp [rp.ne']

theorem arbitrary_radial_energy {T lo hi:ℝ}(tp:0<T)(lp:0<lo)(hl:lo≤hi)
    (b d:ℝ)(X P H:ℝ→ℝ)(xc:ContinuousOn X (Icc lo hi))
    (hd:∀r∈Ioo lo hi,HasDerivAt X (P r) r)
    (hp:∀r∈Icc lo hi,0<H r)
    (pi:IntervalIntegrable P volume lo hi)
    (ei:IntervalIntegrable (fun r=>radialEnergy T r (H r) (P r) (fluxField b r) (fluxField d r)) volume lo hi):
    4*π*T*chargeNorm b d*(X hi-X lo) ≤
      ∫r in lo..hi,radialEnergy T r (H r) (P r) (fluxField b r) (fluxField d r):=by
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl xc hd pi,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hl (pi.const_mul _) ei
  intro r hr
  have rp:=lp.trans_le hr.1
  have e:=BPS_bound (hp r hr) tp (P r) (fluxField b r) (fluxField d r)
  have a:=mul_le_mul_of_nonneg_left e (show 0≤4*π*r^2 by positivity [Real.pi_pos])
  rw [chargeNorm_flux rp] at a
  have s:4*π*r^2*(T*(abs (P r))*(chargeNorm b d/r^2))=4*π*T*chargeNorm b d*(abs (P r)):=by
    field_simp [rp.ne']
  rw [s] at a
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity [Real.pi_pos,chargeNorm_nonneg b d])).trans a

theorem measured_spike_energy {lo hi:ℝ}(lp:0<lo)(hh:lo≤hi)
    (T b d:ℝ)(H:ℝ→ℝ)(hp:∀r∈Icc lo hi,0<H r):
    (∫r in lo..hi,radialEnergy T r (H r) (deriv (spike (chargeNorm b d) 0) r)
      (fluxField b r) (fluxField d r))=
    4*π*T*chargeNorm b d*(spike (chargeNorm b d) 0 hi-spike (chargeNorm b d) 0 lo):=by
  have h:(∫r in lo..hi,radialEnergy T r (H r) (deriv (spike (chargeNorm b d) 0) r)
      (fluxField b r) (fluxField d r))=∫r in lo..hi,4*π*T*chargeNorm b d^2/r^2:=by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh]
    intro r hr;exact true_spike_density (lp.trans_le hr.1) (hp r hr) T b d
  rw [h]
  have c:ContinuousOn (spike (chargeNorm b d) 0) (Icc lo hi):=by
    unfold spike
    exact continuousOn_const.sub (continuousOn_const.div continuousOn_id (fun r hr=>(lp.trans_le hr.1).ne'))
  have ci:ContinuousOn (fun r:ℝ=>chargeNorm b d/r^2) (Icc lo hi):=
    continuousOn_const.div ((continuous_id.pow 2).continuousOn) (fun r hr=>by
      change r^2≠0;exact pow_ne_zero _ (lp.trans_le hr.1).ne')
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh c
    (fun r hr=>spike_jet (lp.trans hr.1) _ _) (ci.intervalIntegrable_of_Icc hh)
  rw [←e,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  ring
#print axioms BPS_bound
#print axioms measuredFlux_actual
#print axioms radial_flux_conservation
#print axioms arbitrary_radial_energy
#print axioms measured_spike_energy
end AdS5CFT4.Moduli.D3BIon
