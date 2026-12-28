import AdS5CFT4.Moduli.HMRebuiltGrowth
import AdS5CFT4.Gauge.ChaosShockFront
/-! Compare the true two-sided entropy growth with an independently
measured shock propagation front in the same neutral 5d geometry.
There is no identification of entropy and butterfly speeds. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real AdS5CFT4.Gauge.Chaos
theorem slower_than_lightcone {L H:ℝ}(lp:0<L)(hp:0<H):
    eng critical<kap L H/screen L H:=by
  have k:0<kap L H/screen L H:=by unfold kap screen;positivity
  have p:0≤eng critical:=by unfold eng;positivity [critical_pos]
  apply (sq_lt_sq₀ p k.le).mp
  rw [(butterfly lp hp).2.1,velocity_formula,div_pow,mul_pow,
    sq_sqrt (by norm_num:0≤(2:ℝ)),sq_sqrt (by norm_num:0≤(3:ℝ)),sq_sqrt (sqrt_nonneg (3:ℝ))]
  have h:1<sqrt (3:ℝ):=by nlinarith [sq_sqrt (show 0≤(3:ℝ) by norm_num),sqrt_nonneg (3:ℝ)]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith
#print axioms slower_than_lightcone
end AdS5CFT4.Moduli.HM
