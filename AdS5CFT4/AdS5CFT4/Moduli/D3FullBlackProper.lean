import AdS5CFT4.Moduli.D3FullBlackCharge
import AdS5CFT4.Moduli.D3VolumeWarpProper
/-! Genuine proper coordinate for the nonextremal D3 warp.
It is obtained by rescaling the independently constructed
extremal warp coordinate at the harmonic length K=C^(1/4),
not by asserting a radial chain rule without an inverse. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real Filter Set VolumeWarp
def scale (L K:ℝ):ℝ:=L/K*exp (8*log (K/L)/3)
def radial (L K y:ℝ):ℝ:=properInv K (y/scale L K)
def chartHorizon (L K h:ℝ):ℝ:=scale L K*fullProper K h
theorem scale_positive {L K:ℝ}(lp:0<L)(kp:0<K):0<scale L K:=by unfold scale;positivity
theorem U_shift {L K r:ℝ}(lp:0<L)(kp:0<K)(rp:0<r):
    U L (K^4) r=fullU K r+log (K/L):=by
  unfold U fullU
  rw [show (r^4+K^4)/L^4=(1+r^4/K^4)*(K/L)^4 by field_simp [lp.ne',kp.ne'] <;>ring,
    log_mul (by positivity) (by positivity),log_pow]
  ring
theorem actual_slope_scale {L K r:ℝ}(lp:0<L)(kp:0<K)(rp:0<r):
    slope L (K^4) r=scale L K*properSlope K r:=by
  unfold slope scale properSlope
  rw [U_shift lp kp rp,show 8*(fullU K r+log (K/L))/3=8*fullU K r/3+8*log (K/L)/3 by ring,exp_add]
  field_simp [lp.ne',kp.ne',rp.ne'] <;>ring
theorem radial_pos {L K:ℝ}(kp:0<K)(y:ℝ):0<radial L K y:=(inv_spec kp _).1
theorem actual_proper_jet {L K:ℝ}(lp:0<L)(kp:0<K)(y:ℝ):
    HasDerivAt (radial L K) (slope L (K^4) (radial L K y))⁻¹ y:=by
  have p:=scale_positive lp kp
  have d:HasDerivAt (fun z:ℝ=>z/scale L K) (1/scale L K) y:=by simpa only [id_eq] using (hasDerivAt_id y).div_const (scale L K)
  have h:HasDerivAt (radial L K) ((properSlope K (radial L K y))⁻¹*(1/scale L K)) y:=
      (inv_jet kp (y/scale L K)).comp y d
  apply h.congr_deriv
  rw [actual_slope_scale lp kp (radial_pos kp y)]
  ring
theorem actual_chart_exterior {L K h y:ℝ}(lp:0<L)(kp:0<K)(hp:0<h)
    (hy:chartHorizon L K h<y):h<radial L K y:=by
  have e:fullProper K h<y/scale L K:=
    (lt_div_iff₀ (scale_positive lp kp)).mpr (by simpa [chartHorizon,mul_comm] using hy)
  have j:=inv_spec kp (y/scale L K)
  rw [←j.2] at e
  exact (fullProper_strict kp).lt_iff_lt hp j.1 |>.mp e
theorem actual_chart_blackf_positive {L K h y:ℝ}(lp:0<L)(kp:0<K)(hp:0<h)
    (hy:chartHorizon L K h<y):0<blackf (h^4) (radial L K y):=by
  have r:=actual_chart_exterior lp kp hp hy
  unfold blackf
  apply sub_pos.mpr
  apply (div_lt_one (pow_pos (radial_pos kp y) 4)).mpr
  exact pow_lt_pow_left₀ r hp.le (by norm_num)
#print axioms actual_slope_scale
#print axioms actual_proper_jet
#print axioms actual_chart_blackf_positive
end AdS5CFT4.Moduli.FullBlackD3
