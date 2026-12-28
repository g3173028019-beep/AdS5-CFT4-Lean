import AdS5CFT4.Moduli.ThermalCircleIntegral
/-! The independently measured finite-T small-circle response with
the true angular orientation. The first coefficient comes from
integrating the regular, vacuum-subtracted original NG density. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalCircle
open Real Filter Set MeasureTheory
open scoped Topology Interval

theorem zero_space_radial {R:ℝ}(Rp:0<R)(θ:ℝ):
    correctedRadial false 0 R 0 θ=R^4/15:=by
  have p: R≠0:=Rp.ne'
  have E:(fun z=>corrected false 0 R z θ)=(fun z=> R/2*z^2-z^4/(2*R)):=by
    funext z
    rw [zero_corrected_space Rp]
    field_simp [p] <;>ring
  have C:Continuous (fun z:ℝ=>R/2*z^2):=by fun_prop
  have D:Continuous (fun z:ℝ=>z^4/(2*R)):=by fun_prop
  unfold correctedRadial
  rw [E,intervalIntegral.integral_sub (C.intervalIntegrable _ _) (D.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,integral_pow,integral_pow]
  norm_num
  field_simp [p] <;>ring

theorem zero_time_radial {R:ℝ}(Rp:0<R)(θ:ℝ):
    correctedRadial true 0 R 0 θ=sin θ^2*R^4/15-R^4/10:=by
  have E:(fun z=>corrected true 0 R z θ)=(fun z=>sin θ^2*corrected false 0 R z θ-z^4/(2*R)):=by
    funext z
    rw [zero_corrected_time Rp,zero_corrected_space Rp]
    ring
  have C:Continuous (fun z=>sin θ^2*corrected false 0 R z θ):=by
    simp_rw [zero_corrected_space Rp]
    fun_prop
  have D:Continuous (fun z:ℝ=>z^4/(2*R)):=by fun_prop
  unfold correctedRadial
  rw [E,intervalIntegral.integral_sub (C.intervalIntegrable _ _) (D.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
    show (∫z in 0..R,corrected false 0 R z θ)=R^4/15 from zero_space_radial Rp θ,
    integral_pow]
  norm_num
  field_simp [Rp.ne'] <;>ring

theorem zero_space_area {R:ℝ}(Rp:0<R):
    correctedArea false 0 R 0=2*Real.pi*R^4/15:=by
  unfold correctedArea
  simp_rw [zero_space_radial Rp]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

theorem zero_time_area {R:ℝ}(Rp:0<R):
    correctedArea true 0 R 0= -2*Real.pi*R^4/15:=by
  unfold correctedArea
  simp_rw [zero_time_radial Rp]
  have E:(fun θ:ℝ=>sin θ^2*R^4/15)=(fun θ=>sin θ^2*(R^4/15)):=by funext θ;ring
  have C:Continuous (fun θ:ℝ=>sin θ^2*R^4/15):=by fun_prop
  rw [intervalIntegral.integral_sub (C.intervalIntegrable _ _) intervalIntegrable_const,E,
    intervalIntegral.integral_mul_const,integral_sin_sq,intervalIntegral.integral_const]
  simp
  ring

theorem cutoff_radial_limit (time:Bool){m R:ℝ}(Rp:0<R)(mp:0≤m)(small:m*R^4≤1/2)(θ:ℝ):
    Tendsto (fun ε=>correctedRadial time m R ε θ) (𝓝[>]0) (𝓝 (correctedRadial time m R 0 θ)):=by
  have C:ContinuousOn (fun z=>corrected time m R z θ) (Icc (0:ℝ) R):=by
    intro z hz
    exact (corrected_cont_z time Rp (lt_of_lt_of_le (by norm_num) (small_f Rp mp small hz)) θ).continuousWithinAt
  have I:IntegrableOn (fun z=>corrected time m R z θ) (uIcc (0:ℝ) R):=by
    rw [uIcc_of_le Rp.le];exact C.integrableOn_Icc
  have T:=intervalIntegral.continuousOn_primitive_interval_left I 0 left_mem_uIcc
  apply T.tendsto.mono_left
  apply nhdsWithin_le_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT Rp] with ε he
  simpa [uIcc_of_le Rp.le] using (show ε∈Icc (0:ℝ) R from ⟨he.1.le,he.2.le⟩)

theorem cutoff_area_limit (time:Bool){m R:ℝ}(Rp:0<R)(mp:0≤m)(small:m*R^4≤1/2):
    Tendsto (fun ε=>correctedArea time m R ε) (𝓝[>]0) (𝓝 (correctedArea time m R 0)):=by
  unfold correctedArea
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>3*R^4)
  · filter_upwards [Ioo_mem_nhdsGT Rp] with ε he
    exact (radial_continuous_angle time Rp mp small he.1.le he.2.le).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT Rp] with ε he
    exact Eventually.of_forall (fun θ _=>corrected_radial_bound time Rp mp small he.1.le he.2.le θ)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun θ _=>cutoff_radial_limit time Rp mp small θ)

/-- Actual vacuum-subtracted integral with physical induced determinant
and fixed anchor; same (ε,R,θ) immersion in each compared background. -/
def actualSubNG (time:Bool)(T L m R ε:ℝ):ℝ:=
  T*∫θ in (0:ℝ)..2*Real.pi,∫z in ε..R,
    (sqrt (gram L m z time (sphereRadius R z) (deriv (sphereRadius R) z) θ).det-
      sqrt (gram L 0 z time (sphereRadius R z) (deriv (sphereRadius R) z) θ).det)

theorem actual_finite_trial (time:Bool){L m R ε:ℝ}(Lp:0<L)(ep:0<ε)(er:ε<R)
    (mp:0≤m)(small:m*R^4≤1/2)(T:ℝ):
    actualSubNG time T L m R ε=T*L^2*m*correctedArea time m R ε:=by
  have Rp:=ep.trans er
  have E(θ:ℝ):(∫z in ε..R,
    (sqrt (gram L m z time (sphereRadius R z) (deriv (sphereRadius R) z) θ).det-
      sqrt (gram L 0 z time (sphereRadius R z) (deriv (sphereRadius R) z) θ).det))=
      (L^2*m)*correctedRadial time m R ε θ:=by
    unfold correctedRadial
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le er.le
    intro z hz
    have zp:=ep.trans hz.1
    have fp:0<f m z:=lt_of_lt_of_le (by norm_num) (small_f Rp mp small ⟨zp.le,hz.2.le⟩)
    change sqrt (gram L m z time (sphereRadius R z) (deriv (sphereRadius R) z) θ).det-
      sqrt (gram L 0 z time (sphereRadius R z) (deriv (sphereRadius R) z) θ).det=
      L^2*m*corrected time m R z θ
    rw [actual_circle_density time Lp zp hz.2 fp θ,
      actual_circle_density time Lp zp hz.2 (by norm_num[f]) θ,
      ←mul_sub]
    have V:density time 0 R z θ=vacuumDensity R z:=by simp [density,vacuumDensity,zero_radicand,sqrt_sq Rp.le]
    rw [V,exact_correction time zp hz.2.le fp]
    ring
  unfold actualSubNG
  simp_rw [E,intervalIntegral.integral_const_mul]
  unfold correctedArea
  ring

def subNG (time:Bool)(T L m R:ℝ):ℝ:=T*L^2*m*correctedArea time m R 0

theorem remove_NG_cutoff (time:Bool){L m R:ℝ}(Lp:0<L)(Rp:0<R)(mp:0≤m)(small:m*R^4≤1/2)(T:ℝ):
    Tendsto (fun ε=>actualSubNG time T L m R ε) (𝓝[>]0) (𝓝 (subNG time T L m R)):=by
  have A:=(cutoff_area_limit time Rp mp small).const_mul (T*L^2*m)
  apply A.congr'
  filter_upwards [Ioo_mem_nhdsGT Rp] with ε he
  exact (actual_finite_trial time Lp he.1 he.2 mp small T).symm

theorem physical_thermal_response (time:Bool){R L α:ℝ}(Rp:0<R)(Lp:0<L)(ap:0<α):
    Tendsto (fun m=>subNG time (1/(2*Real.pi*α)) L m R/m) (𝓝[>]0)
      (𝓝 ((if time then -1 else 1)*(L^2/α)*R^4/15)):=by
  have A:=(area_m_limit time Rp).const_mul ((1/(2*Real.pi*α))*L^2)
  have B:(1/(2*Real.pi*α))*L^2*correctedArea time 0 R 0=
      (if time then -1 else 1)*(L^2/α)*R^4/15:=by
    cases time
    · rw [zero_space_area Rp];simp
      field_simp [Real.pi_ne_zero,ap.ne'] <;>ring
    · rw [zero_time_area Rp];simp
      field_simp [Real.pi_ne_zero,ap.ne'] <;>ring
  rw [B] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with m mp
  unfold subNG
  field_simp [(show (0:ℝ)<m from mp).ne']

theorem temperature_normalization {L H:ℝ}(Lp:0<L)(Hp:0<H):
    mu L H=(Real.pi/Polyakov.β L H)^4:=by
  unfold mu Polyakov.β
  field_simp [Real.pi_ne_zero,Lp.ne',Hp.ne']

#print axioms zero_space_area
#print axioms zero_time_area
#print axioms remove_NG_cutoff
#print axioms physical_thermal_response
#print axioms temperature_normalization
end AdS5CFT4.Moduli.ThermalCircle
