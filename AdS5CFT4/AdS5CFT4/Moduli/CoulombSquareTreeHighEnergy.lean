import AdS5CFT4.Moduli.CoulombSquareTreeAmplitude
/-! Real high-energy limit of the *same* fixed ordered four-W
amplitude and polarizations on both sides of the selected
longitudinal/Goldstone comparison. The nonzero values exclude
a vacuous on-shell three-point Ward identity. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal.Square
open Real Filter Set
open scoped Topology

def energy(k:ℝ):ℝ:=sqrt (1+k^2)

theorem energy_pos(k:ℝ):0 < energy k:=by unfold energy;positivity
theorem energy_shell(k:ℝ):energy k^2=1+k^2:=by unfold energy;rw [sq_sqrt (by positivity)]

theorem actual_gold_reparam {k:ℝ}(kp:0<k):
    goldAmplitude (energy k) k=2-(k^2)⁻¹/((k^2)⁻¹+2)-
      3*(k^2)⁻¹/(2*((k^2)⁻¹+1)):=by
  rw [gold_simplified (energy_shell k)]
  have h:0<k^2:=sq_pos_of_pos kp
  have h1:0<(k^2)⁻¹+1:=by positivity
  have h2:0<(k^2)⁻¹+2:=by positivity
  have h3:0<1+2*k^2:=by positivity
  have h4:0<1+k^2:=by positivity
  field_simp [kp.ne',h1.ne',h2.ne',h3.ne',h4.ne']
  <;>ring

theorem energy_ratio_factor {k:ℝ}(kp:0<k):
    energy k=k*sqrt (1+(k^2)⁻¹):=by
  unfold energy
  calc
    _=sqrt (k^2*(1+(k^2)⁻¹)):=by congr 1; field_simp [kp.ne'] <;>ring
    _=sqrt (k^2)*sqrt (1+(k^2)⁻¹):=sqrt_mul (sq_nonneg k) _
    _=_:=by rw [sqrt_sq kp.le]

theorem actual_long_reparam {k:ℝ}(kp:0<k):
    longAmplitude (energy k) k= -4/(sqrt (1+(k^2)⁻¹)*(2+(k^2)⁻¹)):=by
  rw [long_simplified (energy_pos k) (energy_shell k),energy_ratio_factor kp]
  have h1:0<1+(k^2)⁻¹:=by positivity
  have h2:0<2+(k^2)⁻¹:=by positivity
  have h3:0<1+2*k^2:=by positivity
  field_simp [kp.ne',(sqrt_pos.mpr h1).ne',h2.ne',h3.ne']
  <;>ring

theorem gold_high_energy:Tendsto (fun k=>goldAmplitude (energy k) k) atTop (𝓝 2):=by
  have K:Tendsto (fun k:ℝ=>(k^2)⁻¹) atTop (𝓝 0):=by
    simpa [inv_pow] using (tendsto_inv_atTop_zero:Tendsto (fun k:ℝ=>k⁻¹) atTop (𝓝 0)).pow 2
  have H:ContinuousAt (fun t:ℝ=>2-t/(t+2)-3*t/(2*(t+1))) 0:=by
    fun_prop (disch:=norm_num)
  have T:=H.tendsto.comp K
  have J:Tendsto (fun k:ℝ=>2-(k^2)⁻¹/((k^2)⁻¹+2)-3*(k^2)⁻¹/(2*((k^2)⁻¹+1)))
    atTop (𝓝 2):=by simpa [Function.comp_def] using T
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
  exact (actual_gold_reparam kp).symm

theorem long_high_energy:Tendsto (fun k=>longAmplitude (energy k) k) atTop (𝓝 (-2)):=by
  have K:Tendsto (fun k:ℝ=>(k^2)⁻¹) atTop (𝓝 0):=by
    simpa [inv_pow] using (tendsto_inv_atTop_zero:Tendsto (fun k:ℝ=>k⁻¹) atTop (𝓝 0)).pow 2
  have H:ContinuousAt (fun t:ℝ=> -4/(sqrt (1+t)*(2+t))) 0:=by
    fun_prop (disch:=norm_num)
  have T:=H.tendsto.comp K
  have J:Tendsto (fun k:ℝ=> -4/(sqrt (1+(k^2)⁻¹)*(2+(k^2)⁻¹))) atTop (𝓝 (-2)):=by
    norm_num [Function.comp_def] at T
    exact T
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
  exact (actual_long_reparam kp).symm

theorem actual_selected_ET:Tendsto (fun k=>longAmplitude (energy k) k+goldAmplitude (energy k) k)
    atTop (𝓝 0):=by
  have H:=long_high_energy.add gold_high_energy
  norm_num at H
  exact H

#print axioms gold_high_energy
#print axioms long_high_energy
#print axioms actual_selected_ET
end AdS5CFT4.Moduli.CoulombLongitudinal.Square
