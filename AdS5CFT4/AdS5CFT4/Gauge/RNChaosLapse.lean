import AdS5CFT4.Moduli.D3ChargedThermo
import AdS5CFT4.Gauge.ChaosKruskal
/-! Actual positive-temperature planar equal-charge RN5 lapse in the
dimensionless horizon coordinate u=r/H, with boundary time/space
scaled by H/L². The charge ratio e is physical, not an arbitrary
shift of the neutral surface gravity. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNChaos
open Real
open AdS5CFT4.Moduli.Charge AdS5CFT4.Moduli.Black
open Ix
def ratio(L H a:ℝ):ℝ:=a^2*L^2/(3*H^6)
def lapse(e u:ℝ):ℝ:=u^2-(1+e)/u^2+e/u^4
def kap(e:ℝ):ℝ:=2-e
def radialFactor(e u:ℝ):ℝ:=(u+1)*(u^4+u^2-e)/u^4
theorem ratio_nonneg {L H:ℝ}(lp:0<L)(hp:0<H)(a:ℝ):0≤ratio L H a:=by unfold ratio;positivity
theorem positive_T_ratio {L H:ℝ}(lp:0<L)(hp:0<H)(a:ℝ):
    0<Tcharged L H a↔ratio L H a<2:=by
  rw [(temperature_range lp hp a).1]
  unfold ratio
  rw [div_lt_iff₀ (by positivity)]
  ring_nf
theorem original_lapse {L H u:ℝ}(lp:0<L)(hp:0<H)(up:0<u)(a:ℝ):
    blackF L (horizonM L H a) a (H*u)=H^2/L^2*lapse (ratio L H a) u:=by
  unfold blackF horizonM ratio lapse
  field_simp [lp.ne',hp.ne',up.ne'] <;>ring
theorem true_dimensionless_metric {L H u:ℝ}(lp:0<L)(hp:0<H)(up:0<u)(a:ℝ)(i j:Ix):
    AdS5CFT4.Gauge.Chaos.scale L H i*AdS5CFT4.Gauge.Chaos.scale L H j*
      metric L (H*u) (blackF L (horizonM L H a) a (H*u)) i j=
        L^2*metric 1 u (lapse (ratio L H a) u) i j:=by
  rw [original_lapse lp hp up]
  cases i <;>cases j <;>simp [AdS5CFT4.Gauge.Chaos.scale,metric,mul_pow]
  all_goals try split_ifs
  all_goals field_simp [lp.ne',hp.ne'] <;>ring
theorem factor_lapse(e:ℝ){u:ℝ}(up:0<u):lapse e u=(u-1)*radialFactor e u:=by
  unfold lapse radialFactor
  field_simp [up.ne'];ring
theorem radial_den_pos {e u:ℝ}(ep:e<2)(up:1≤u):0<u^4+u^2-e:=by
  have X:1≤u^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr up) (show 0≤u+1 by linarith)]
  have Y:1≤u^4:=by nlinarith [mul_nonneg (sub_nonneg.mpr X) (show 0≤u^2+1 by positivity)]
  linarith
theorem factor_pos {e u:ℝ}(ep:e<2)(up:1≤u):0<radialFactor e u:=by
  unfold radialFactor
  have U:0<u:=by linarith
  exact div_pos (mul_pos (by linarith) (radial_den_pos ep up)) (by positivity)
theorem exterior_lapse {e u:ℝ}(ep:e<2)(up:1<u):0<lapse e u:=by
  rw [factor_lapse e (by linarith)]
  exact mul_pos (sub_pos.mpr up) (factor_pos ep up.le)
theorem factor_horizon(e:ℝ):radialFactor e 1=2*kap e:=by unfold radialFactor kap;norm_num <;>ring
theorem true_temperature {L H:ℝ}(lp:0<L)(hp:0<H)(a:ℝ):
    kap (ratio L H a)*H/L^2=2*Real.pi*Tcharged L H a:=by
  unfold kap ratio Tcharged
  field_simp [lp.ne',hp.ne',Real.pi_ne_zero];ring
#print axioms true_dimensionless_metric
#print axioms true_temperature
end AdS5CFT4.Gauge.RNChaos
