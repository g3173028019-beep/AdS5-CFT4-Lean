import AdS5CFT4.Moduli.D3ShellStripWidth

/-! Genuine integrable turning-parametrized area-stationary branch on
every positive finite interval and uniform half-width bound. The full
strip is the reflection of this branch. Area stationarity refers to
the selected symmetry-reduced regular first integral only. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Strip
open Real Set Filter MeasureTheory
open scoped Topology Interval

theorem velocity_meas (Q R m:ℝ):Measurable (regVelocity Q R m):=by
  unfold regVelocity slope weight radialWarp radial
  fun_prop

theorem velocity_cont_at {Q R m t:ℝ}(qp:0<Q)(mp:0<m)(tp:0<t):
    ContinuousAt (regVelocity Q R m) t:=by
  have RP:0<radial m t:=mp.trans (radial_gt mp tp)
  have rC:Continuous (radial m):=by unfold radial;fun_prop
  have WC:ContinuousAt (fun s:ℝ=>radialWarp Q R (radial m s)) t:=by
    unfold radialWarp
    have D:ContinuousAt (fun s:ℝ=>max R (radial m s)^4) t:=
      ((continuous_const.max rC).pow 4).continuousAt
    have N:(max R (radial m t))^4≠0:=pow_ne_zero 4 (String.max_pos R RP).ne'
    exact continuousAt_const.div D N
  have BC:ContinuousAt (fun s:ℝ=>weight Q R (radial m s)) t:=
    (rC.pow 5).continuousAt.mul WC.sqrt
  have D:(1+t^2)*t>0:=by positivity
  have K:=D.trans_le (denominator_bound (R:=R) qp mp tp)
  unfold regVelocity slope
  refine (by fun_prop : ContinuousAt (fun s:ℝ=>2*m*s) t).mul
    (WC.sqrt.div ?_ K.ne')
  exact (((BC.div continuousAt_const (weight_pos (R:=R) qp mp).ne').pow 2).sub
    continuousAt_const).sqrt

theorem velocity_integrable {Q R m b:ℝ}(qp:0<Q)(mp:0<m)(bp:0≤b):
    IntervalIntegrable (regVelocity Q R m) volume 0 b:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le bp]
  apply Integrable.mono' (g:=fun _=>prefactor Q R m) (integrableOn_const (by simp))
    (velocity_meas Q R m).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (regVelocity_nonneg qp mp ht.1)]
  apply (velocity_bound qp mp ht.1).trans
  apply div_le_self
  · unfold prefactor;positivity
  · linarith [sq_nonneg t]

def halfWidth (Q R m b:ℝ):ℝ:=∫t in 0..b,regVelocity Q R m t

theorem actual_profile {Q R m t:ℝ}(qp:0<Q)(mp:0<m)(tp:0<t):
    HasDerivAt (halfWidth Q R m) (regVelocity Q R m t) t ∧
    moment Q R (radial m t) (regVelocity Q R m t/(2*m*t))=weight Q R m:=by
  constructor
  · exact intervalIntegral.integral_hasDerivAt_right (velocity_integrable qp mp tp.le)
      (velocity_meas Q R m).stronglyMeasurable.stronglyMeasurableAtFilter
      (velocity_cont_at qp mp tp)
  · have E:regVelocity Q R m t/(2*m*t)=slope Q R m (radial m t):=by
      unfold regVelocity
      field_simp [mp.ne',tp.ne']
    rw [E]
    exact (actual_momentum_slope qp mp (radial_gt mp tp) (slope_pos qp mp (radial_gt mp tp)).le).mpr rfl

theorem halfWidth_nonneg {Q R m b:ℝ}(qp:0<Q)(mp:0<m)(bp:0≤b):
    0≤halfWidth Q R m b:=by
  apply intervalIntegral.integral_nonneg bp
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h|h
  · simp [←h,regVelocity]
  · exact regVelocity_nonneg qp mp h

theorem width_integral_bound {Q R m b:ℝ}(qp:0<Q)(mp:0<m)(bp:0≤b):
    halfWidth Q R m b≤prefactor Q R m*(π/2):=by
  have G:Continuous (fun t:ℝ=>prefactor Q R m/(1+t^2)):=
    continuous_const.div (show Continuous (fun t:ℝ=>1+t^2) from
      continuous_const.add (continuous_id.pow 2)) (fun t=>by
        change 1+t^2≠0
        positivity)
  have J:=intervalIntegral.integral_mono_on_of_le_Ioo bp
    (velocity_integrable (R:=R) qp mp bp) (G.intervalIntegrable _ _)
    (fun t ht=>velocity_bound (R:=R) qp mp ht.1)
  unfold halfWidth
  have E:(∫t in 0..b,prefactor Q R m/(1+t^2))=prefactor Q R m*arctan b:=by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_one_add_sq,arctan_zero,sub_zero]
  rw [E] at J
  exact J.trans (mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two b).le (by
    unfold prefactor;positivity))

/-- Bounds for all cutoff widths, and both tails m→0, m→∞. -/
theorem shell_width_bounds {Q R m b:ℝ}(qp:0<Q)(Rp:0<R)(mp:0<m)(bp:0≤b):
    2*halfWidth Q R m b≤2*π*sqrt Q/R ∧
    2*halfWidth Q R m b≤2*π*sqrt Q/m ∧
    2*halfWidth Q R m b≤2*π*m*sqrt Q/R^2:=by
  have H:=width_integral_bound (R:=R) qp mp bp
  obtain ⟨A,B,C⟩:=prefactor_bounds qp Rp mp
  have a:=mul_le_mul_of_nonneg_right A (by positivity : 0≤π/2)
  have b':=mul_le_mul_of_nonneg_right B (by positivity : 0≤π/2)
  have c:=mul_le_mul_of_nonneg_right C (by positivity : 0≤π/2)
  constructor
  · convert mul_le_mul_of_nonneg_left (H.trans a) (by norm_num : 0≤(2:ℝ)) using 1 <;>ring
  constructor
  · convert mul_le_mul_of_nonneg_left (H.trans b') (by norm_num : 0≤(2:ℝ)) using 1 <;>ring
  · convert mul_le_mul_of_nonneg_left (H.trans c) (by norm_num : 0≤(2:ℝ)) using 1 <;>ring

#print axioms actual_profile
#print axioms shell_width_bounds
end AdS5CFT4.Moduli.UniformShell.Strip
