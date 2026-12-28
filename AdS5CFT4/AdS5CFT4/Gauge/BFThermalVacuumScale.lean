import AdS5CFT4.Gauge.BFThermalMixedScale
/-! Compare the independently derived finite-temperature BF threshold
to the vacuum K0 negative mode using the same physical logarithmic
boundary condition. The vacuum leaf used the opposite sign of log,
so its κ_vac is minus the thermal κ. No equality of spectra assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real AdS5CFT4.Moduli.BFScreen
open AdS5CFT4.Moduli.BFMixed
theorem thermal_vacuum_scale {T mScale k:ℝ}(Tp:0<T)(mp:0 < mScale)
    (H:mixedRatio T mScale=k):
    T/poleScale mScale (-k)=2*exp (-logConstant)/π:=by
  rw [(thermal_critical_scale Tp mp).mp H]
  unfold poleScale
  rw [show logConstant-(-k)=logConstant+k by ring,exp_add,exp_neg]
  field_simp [mp.ne',pi_ne_zero,(exp_pos k).ne',(exp_pos logConstant).ne']
  <;>ring
#print axioms thermal_vacuum_scale
end AdS5CFT4.Gauge.MassThermal
