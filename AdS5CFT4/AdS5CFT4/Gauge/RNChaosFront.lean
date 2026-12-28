import AdS5CFT4.Gauge.RNChaosShock
import AdS5CFT4.Gauge.ChaosShockFront
/-! The normalized three-dimensional Green kernel is reused for the
genuinely charged screening coefficient. Boundary length and time are
both in the original physical units. The selected classical junction
has a point-source normalization and exact ballistic front, not an OTO
correlator theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChaos
open Real Filter Set
open scoped Topology Interval
def physicalQ(L H a:ℝ):ℝ:=a*L^2/H^3
theorem actual_electric_rescale {L H u:ℝ}(lp:0<L)(hp:0<H)(up:0<u)(a:ℝ):
    AdS5CFT4.Moduli.Charge.phi H a (H*u)*(L^2/H)=electricPotential (physicalQ L H a) u:=by
  unfold AdS5CFT4.Moduli.Charge.phi electricPotential physicalQ
  field_simp [lp.ne',hp.ne',up.ne'] <;> ring
theorem actual_electric_horizon {e:ℝ}(ep:e<2)(L H a:ℝ):
    let C:=fun x=>electricD (physicalQ L H a) (radius e ep x)*nullCoef e ep x
    C 0= -2*physicalQ L H a/kap e ∧ ContinuousAt C 0:=by
  dsimp
  constructor
  · rw [radius_horizon ep,(horizon_values ep).1]
    unfold electricD;norm_num;ring
  · have D:ContinuousAt (electricD (physicalQ L H a)) 1:=by unfold electricD;fun_prop (disch := norm_num)
    have R:ContinuousAt (radius e ep) 0:=(radius_jet ep).hasDerivAt.continuousAt
    have E:ContinuousAt (fun x=>electricD (physicalQ L H a) (radius e ep x)) 0:=by
      change ContinuousAt (electricD (physicalQ L H a) ∘ radius e ep) 0
      apply ContinuousAt.comp _ R
      rw [radius_horizon ep];exact D
    exact E.mul (actual_null_coef_jet ep).continuousAt
theorem physical_screen_sq {L H a:ℝ}(lp:0<L)(hp:0<H)(ep:ratio L H a<2):
    (physicalScreen L H a)^2=3*kap (ratio L H a)*H^2/L^4:=by
  have K:0<kap (ratio L H a):=sub_pos.mpr ep
  unfold physicalScreen
  rw [div_pow,mul_pow,sq_sqrt (by positivity:0≤3*kap (ratio L H a))]
  ring
theorem screen_positive {L H a:ℝ}(lp:0<L)(hp:0<H)(ep:ratio L H a<2):
    0<physicalScreen L H a:=by
  have K:0<kap (ratio L H a):=sub_pos.mpr ep
  unfold physicalScreen
  positivity
def front(L H a t R:ℝ):ℝ:=AdS5CFT4.Gauge.Chaos.shock (physicalLyapunov L H a) (physicalScreen L H a) t R
theorem front_actual_growth {L H a c:ℝ}(cp:0<c):
    Tendsto (fun t:ℝ=>log (front L H a t (c*t))/t) atTop
      (𝓝 (physicalLyapunov L H a-physicalScreen L H a*c)):=
  AdS5CFT4.Gauge.Chaos.ray_growth cp _ _
theorem front_zero_growth {L H a c:ℝ}(lp:0<L)(hp:0<H)(ep:ratio L H a<2)(cp:0<c):
    Tendsto (fun t:ℝ=>log (front L H a t (c*t))/t) atTop (𝓝 0) ↔ c=butterfly L H a:=by
  have S:=screen_positive lp hp ep
  constructor
  · intro h
    have z:=tendsto_nhds_unique (front_actual_growth (L:=L) (H:=H) (a:=a) cp) h
    unfold butterfly
    apply (eq_div_iff S.ne').2
    linear_combination -z
  · rintro rfl
    have z:physicalLyapunov L H a-physicalScreen L H a*butterfly L H a=0:=by
      unfold butterfly;field_simp [S.ne'];ring
    simpa [z] using front_actual_growth (L:=L) (H:=H) (a:=a) cp
theorem actual_radial_point_source {L H a R:ℝ}(l:0<L)(h:0<H)(ep:ratio L H a<2)(rp:0<R)
    (p d e:ℝ→ℝ)(dp:∀r∈Icc 0 R,HasDerivAt p (d r) r)
    (dd:∀r∈Icc 0 R,HasDerivAt d (e r) r)(ec:ContinuousOn e (Icc 0 R))
    (pz:p R=0)(dz:d R=0):
    (∫r in (0:ℝ)..R,4*π*r^2*AdS5CFT4.Gauge.Chaos.yukawa (physicalScreen L H a) r*
      (-e r-2/r*d r+(3*kap (ratio L H a)*H^2/L^4)*p r))=p 0:=by
  rw [←physical_screen_sq l h ep]
  exact AdS5CFT4.Gauge.Chaos.point_source _ rp _ _ _ dp dd ec pz dz
#print axioms actual_electric_rescale
#print axioms actual_electric_horizon
#print axioms front_zero_growth
#print axioms actual_radial_point_source
end AdS5CFT4.Gauge.RNChaos
