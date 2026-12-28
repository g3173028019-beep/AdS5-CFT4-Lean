import AdS5CFT4.Gauge.VaidyaSmoothShell
/-! The true smooth null-dust shells have the delta-flux weak limit
against every continuous real advanced-time probe. The integral is
over [0,ε], the support of the actual mass derivative, and the shell
mass jump is checked by its original FTC. No substitution of a
distributional stress into nonlinear Einstein products is made. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya
open Real Set Filter MeasureTheory
open scoped Topology Interval
def shellProbe (m₀ m₁ ε:ℝ) (φ:ℝ→ℝ):ℝ:=
  ∫t in (0:ℝ)..ε,φ t*shellRate m₀ m₁ ε t
theorem shell_probe_bound {m₀ m₁ ε δ:ℝ} (he:0<ε) (hm:m₀≤m₁) (hd:0≤δ)
    {φ:ℝ→ℝ} (C:Continuous φ) (B:∀t∈Icc (0:ℝ) ε,‖φ t-φ 0‖≤δ):
    ‖shellProbe m₀ m₁ ε φ-φ 0*(m₁-m₀)‖≤δ*(m₁-m₀):=by
  have R:=shellRate_cont m₀ m₁ ε
  have A:Continuous (fun t=>φ t*shellRate m₀ m₁ ε t):=C.mul R
  have E:Continuous (fun t=>φ 0*shellRate m₀ m₁ ε t):=continuous_const.mul R
  have F:Continuous (fun t=>(φ t-φ 0)*shellRate m₀ m₁ ε t):=(C.sub continuous_const).mul R
  have H:shellProbe m₀ m₁ ε φ-φ 0*(m₁-m₀)=
      ∫t in (0:ℝ)..ε,(φ t-φ 0)*shellRate m₀ m₁ ε t:=by
    unfold shellProbe
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (A.intervalIntegrable 0 ε) (E.intervalIntegrable 0 ε),
      intervalIntegral.integral_const_mul,shell_rate_integral he]
  rw [H]
  refine (intervalIntegral.norm_integral_le_integral_norm he.le).trans ?_
  have J:Continuous (fun t:ℝ=>δ*shellRate m₀ m₁ ε t):=continuous_const.mul R
  have W:(∫t in (0:ℝ)..ε,‖(φ t-φ 0)*shellRate m₀ m₁ ε t‖)≤
      ∫t in (0:ℝ)..ε,δ*shellRate m₀ m₁ ε t:=by
    apply intervalIntegral.integral_mono_on he.le (F.norm.intervalIntegrable 0 ε) (J.intervalIntegrable 0 ε)
    intro t ht
    rw [norm_mul,Real.norm_eq_abs (shellRate m₀ m₁ ε t),abs_of_nonneg (shell_rate_nonneg he hm t)]
    exact mul_le_mul_of_nonneg_right (B t ht) (shell_rate_nonneg he hm t)
  rw [intervalIntegral.integral_const_mul,shell_rate_integral he] at W
  exact W
theorem true_shell_weak_limit {m₀ m₁:ℝ} (hm:m₀≤m₁) {φ:ℝ→ℝ} (C:Continuous φ):
    Tendsto (fun ε:ℝ=>shellProbe m₀ m₁ ε φ) (𝓝[>] (0:ℝ)) (𝓝 (φ 0*(m₁-m₀))) :=by
  apply Metric.tendsto_nhds.mpr
  intro η hy
  let δ:=η/(m₁-m₀+1)
  have M:0≤m₁-m₀:=sub_nonneg.mpr hm
  have dp:0<δ:=div_pos hy (by positivity)
  obtain ⟨r,rp,R⟩:=Metric.continuousAt_iff.mp C.continuousAt δ dp
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds rp)] with ε (he:0<ε) hε
  have B(t:ℝ)(ht:t∈Icc (0:ℝ) ε):‖φ t-φ 0‖≤δ:=by
    rw [←dist_eq_norm]
    apply (R ?_).le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hε
  have A:=shell_probe_bound he hm dp.le C B
  rw [dist_eq_norm]
  apply A.trans_lt
  unfold δ
  have p:0<m₁-m₀+1:=by positivity
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ p).mpr
  nlinarith
theorem actual_flux_probe_limit {L G r m₀ m₁:ℝ} (hl:0<L) (hr:0<r) (hm:m₀≤m₁)
    {φ:ℝ→ℝ} (C:Continuous φ):
    Tendsto (fun ε:ℝ=>∫t in (0:ℝ)..ε,φ t*incomingPower L G (shellRate m₀ m₁ ε t) r)
      (𝓝[>] (0:ℝ)) (𝓝 (φ 0*(energyDensity L G m₁-energyDensity L G m₀))) :=by
  have A:=(true_shell_weak_limit hm C).const_mul (3/(16*Real.pi*G*L^5))
  convert A using 1
  · funext ε
    unfold shellProbe
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    change φ t*incomingPower L G (shellRate m₀ m₁ ε t) r=(3/(16*Real.pi*G*L^5))*(φ t*shellRate m₀ m₁ ε t)
    rw [radial_power hl hr]
    unfold energyDensity
    ring
  · unfold energyDensity;ring
#print axioms true_shell_weak_limit
#print axioms actual_flux_probe_limit
end AdS5CFT4.Gauge.Vaidya
