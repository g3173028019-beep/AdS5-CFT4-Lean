import AdS5CFT4.Gauge.ThermalCubicRadial
/-! Bind the thermal contact to the physical logarithmic source
rather than horizon normalization. The actual exponent/mass and
regularity were checked by the original canonical KG calculation.
No differentiation of a mere logarithmic little-o is used here. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalCubic
open Real Filter Set
open scoped Topology
open AdS5CFT4.Gauge.MassThermal
def sourceMarker(h x:ℝ):ℝ:=(uvZ h x)^2*(-log (uvZ h x))
def unitD(h x:ℝ):ℝ:=π/(4*h^2)*profilePrime (1/2) x
def unitDD(h x:ℝ):ℝ:=π/(4*h^2)*profileSecond (1/2) x
theorem actual_unit_jets {h x:ℝ}(hx:0<x):
    HasDerivAt (unitField h) (unitD h x) x ∧
    HasDerivAt (unitD h) (unitDD h x) x:=by
  exact ⟨(profile_jet (by norm_num) (by norm_num) hx).const_mul _,
    (profile_second_jet (by norm_num) (by norm_num) hx).const_mul _⟩
theorem actual_unit_equation {h x:ℝ}(hx:0<x):
    compactWave (1/2) x (unitField h x) (unitD h x) (unitDD h x)=0:=by
  have A:=actual_profile_eom (show 0<(1/2:ℝ) by norm_num) (by norm_num) hx
  unfold compactWave at A ⊢
  unfold unitField unitD unitDD
  linear_combination (π/(4*h^2))*A
theorem actual_horizon(h:ℝ):unitField h 1=π/(4*h^2):=by
  unfold unitField
  rw [exact_regular_horizon (show 0<(1/2:ℝ) by norm_num) (by norm_num),mul_one]
theorem actual_log_source {h:ℝ}(hh:0<h):
    Tendsto (fun x=>unitField h x/sourceMarker h x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have A:Tendsto (fun x=>π*(profile (1/2) x/(x^(1/2:ℝ)*(-log x)))) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    convert actual_BF_normalized_log.const_mul π using 1
    field_simp [pi_ne_zero]
  have L:Tendsto (fun x:ℝ=> -log x) (𝓝[>] (0:ℝ)) atTop:=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have B:Tendsto (fun x:ℝ=>1+(4*log h)/(-log x)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa using ((tendsto_const_nhds (x:=4*log h)).div_atTop L).const_add 1
  have C:=B.inv₀ one_ne_zero
  have D:=A.mul C
  simp only [inv_one,mul_one] at D
  apply D.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),B.eventually_ne one_ne_zero] with x hx hz
  have X:uvZ h x>0:=div_pos (rpow_pos_of_pos hx.1 _) hh
  have Y:log (uvZ h x)=(1/4)*log x-log h:=by
    unfold uvZ
    rw [log_div (rpow_pos_of_pos hx.1 _).ne' hh.ne',log_rpow hx.1]
  have Z:(uvZ h x)^2=x^(1/2:ℝ)/h^2:=by
    unfold uvZ
    rw [div_pow,←rpow_natCast,←rpow_mul hx.1.le]
    norm_num
  have Q:log x≠0:=(log_neg hx.1 hx.2).ne
  have R:4*log h-log x≠0:=by
    intro E
    apply hz
    have T:1+4*log h/(-log x)=(4*log h-log x)/(-log x):=by field_simp [Q] <;>ring
    rw [T,E,zero_div]
  unfold unitField sourceMarker
  rw [Y,Z]
  field_simp [hh.ne',Q,R,(rpow_pos_of_pos hx.1 (1/2:ℝ)).ne',
    show -((1/4)*log x-log h)≠0 by intro H;apply R;linarith,
    hz] <;>ring
#print axioms actual_unit_equation
#print axioms actual_horizon
#print axioms actual_log_source
end AdS5CFT4.Gauge.ThermalCubic
