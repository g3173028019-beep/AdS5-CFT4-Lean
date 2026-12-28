import AdS5CFT4.Gauge.STUIncoherentZero
/-! Actual unit arbitrary-source UV and normalizable metric shift;
horizon regularity of the exact analytic static solution follows from
positive B_i and P, no assumption of real finite-frequency existence. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real Filter AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
theorem B_atTop(Q:Charge)(i:Fin 3):Tendsto (fun r=>B Q r i) atTop atTop:=
  (tendsto_pow_atTop (by decide:2≠0)).atTop_add tendsto_const_nhds
theorem actual_mode_UV (Q:Charge)(a:Vec)(i:Fin 3):Tendsto (fun r=>modeA Q a r i) atTop (𝓝 (a i)):=by
  have H : Tendsto (fun r=>sqrt (Q i)*overlap Q a/(2*B Q r i)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((B_atTop Q i).const_mul_atTop (by norm_num:0<(2:ℝ)))
  simpa [modeA] using (tendsto_const_nhds.sub H :
    Tendsto (fun r=>a i-sqrt (Q i)*overlap Q a/(2*B Q r i)) atTop (𝓝 (a i-0)))
theorem P_over_r2_atTop(Q:Charge)(qp:∀i,0≤Q i):
    Tendsto (fun r:ℝ=>P Q r/r^2) atTop atTop:=by
  apply tendsto_atTop_mono' _ _ (tendsto_pow_atTop (by decide:4≠0))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have rp:0<r:=by linarith
  have R:0<r^2:=by positivity
  have H(i:Fin 3):r^2≤B Q r i:=by unfold B;linarith [qp i]
  apply (le_div_iff₀ R).2
  unfold P
  have E: r^2*r^2*r^2 ≤ B Q r 0*B Q r 1*B Q r 2:=
    mul_le_mul (mul_le_mul (H 0) (H 1) R.le (Bpos rp qp 0).le) (H 2) (by positivity) (by positivity [Bpos rp qp 0,Bpos rp qp 1])
  nlinarith
theorem actual_metric_UV(Q:Charge)(qp:∀i,0≤Q i)(M:ℝ)(a:Vec):
    Tendsto (modeV Q M a) atTop (𝓝 0):=by
  have H : Tendsto (fun r=>sqrt M*overlap Q a/2/(P Q r/r^2)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (P_over_r2_atTop Q qp)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have rp:0<r:=by linarith
  unfold modeV
  field_simp [rp.ne',(Ppos rp qp).ne']
  <;>ring
theorem horizon_momenta {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(a:Vec)(i:Fin 3):
    modeP Q (horizonM Q h) a h i=0∧kinetic Q (horizonM Q h) h i=0:=by
  have M:0<horizonM Q h:=by unfold horizonM;positivity [Ppos hp qp]
  constructor
  · unfold modeP
    rw [horizon_zero hp,mul_zero,zero_div]
  · rw [(physical_coefficients M hp qp i).2.2,horizon_zero hp,mul_zero,zero_div]
#print axioms actual_mode_UV
#print axioms actual_metric_UV
#print axioms horizon_momenta
end AdS5CFT4.Gauge.STUIncoherent
