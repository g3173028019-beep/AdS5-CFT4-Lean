import AdS5CFT4.Moduli.HMLogCollar
/-! Post-CP3 reconstruction: true regular crossing branch, physical
boundary static time at a finite *fixed radial* UV cutoff R≥2.
The reflected second sheet has the same area. Because the difference
area − e(a) × EF clock is uniformly bounded, the actual late area/time
ratio is v_E, not just the maximizing interior potential. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real Filter Set MeasureTheory
open scoped Topology Interval
def wallTip(a R:ℝ):ℝ:=sqrt (R-a)
def wallClock(a R:ℝ):ℝ:=∫y in (0:ℝ)..wallTip a R,clockElement a y
def wallArea(a R:ℝ):ℝ:=∫y in (0:ℝ)..wallTip a R,areaElement a y
def wallTime(a R:ℝ):ℝ:=ingoingTime a (wallTip a R)-tortoise R
def bothArea(a R:ℝ):ℝ:=2*wallArea a R
theorem wall_position {a R:ℝ}(h:a∈Ioo critical 1)(R2:2≤R):1≤wallTip a R ∧ depth a (wallTip a R)=R ∧ wallTip a R≤sqrt R:=by
  have g:0≤R-a:=by linarith [h.2]
  have ap:=critical_pos.trans h.1
  unfold wallTip
  refine ⟨?_,?_,sqrt_le_sqrt (by linarith)⟩
  · simpa using sqrt_le_sqrt (show 1≤R-a by linarith [h.2])
  · unfold depth;rw [sq_sqrt g];ring
theorem wall_clock_diverges {R:ℝ}(R2:2≤R):Tendsto (fun a=>wallClock a R) (𝓝[>] critical) atTop:=by
  apply tendsto_atTop_mono' _ _ late_delay
  filter_upwards [Ioo_mem_nhdsGT crit_lt] with a h
  have Y:=wall_position h R2
  unfold delay wallClock
  apply intervalIntegral.integral_mono_interval le_rfl zero_le_one Y.1 _ (clock_int h le_rfl (zero_le_one.trans Y.1))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact (div_pos (area_pos h.1 y) (right_chart h hy.1.le)).le
theorem finite_diff_density {a R y:ℝ}(h:a∈Ioo critical 1)(R2:2≤R)(hy:y∈Icc 0 (wallTip a R)):
    0≤areaElement a y-eng a*clockElement a y ∧
    areaElement a y-eng a*clockElement a y≤2*sqrt R*R^4/eng a:=by
  have ep:=eng_pos h
  have yp:=hy.1
  have sp:0≤S a y:=mul_nonneg yp (tipD_pos h.1 y).le
  have Y:=wall_position h R2
  have dp:0<depth a y:=depth_pos h.1 y
  have dr:depth a y≤R:=by
    rw [←Y.2.1];unfold depth;linarith only [pow_le_pow_left₀ yp hy.2 2]
  have eq:areaElement a y-eng a*clockElement a y=2*y*(depth a y)^4/(S a y+eng a):=by
    have divn:(S a y+eng a)≠0:=(right_chart h yp).ne'
    have rat:1-eng a/(S a y+eng a)=S a y/(S a y+eng a):=by field_simp [divn] <;>ring
    calc
      _=areaElement a y*(1-eng a/(S a y+eng a)):=by unfold clockElement;ring
      _=areaElement a y*S a y/(S a y+eng a):=by rw [rat];ring
      _=2*y*depth a y^4/(S a y+eng a):=by
        have z:areaElement a y*S a y=2*y*depth a y^4:=by unfold areaElement S;field_simp [(tipD_pos h.1 y).ne'] <;>ring
        rw [z]
  rw [eq]
  constructor
  · exact div_nonneg (by positivity) (right_chart h yp).le
  · apply (div_le_div_iff₀ (right_chart h yp) ep).mpr
    have n:2*y*depth a y^4≤2*sqrt R*R^4:=by
      have yy:=hy.2.trans Y.2.2
      gcongr
    have k:=mul_le_mul_of_nonneg_right n ep.le
    have j:=mul_le_mul_of_nonneg_left (show eng a≤S a y+eng a from le_add_of_nonneg_left sp) (show 0≤2*sqrt R*R^4 by positivity)
    linarith only [k,j]
theorem finite_diff {a R:ℝ}(h:a∈Ioo critical 1)(R2:2≤R):
    0≤wallArea a R-eng a*wallClock a R ∧
    wallArea a R-eng a*wallClock a R≤2*R^5/eng a:=by
  have Y:=wall_position h R2
  have Hp:0≤wallTip a R:=zero_le_one.trans Y.1
  have A:IntervalIntegrable (areaElement a) volume 0 (wallTip a R):=(cont_area h.1).intervalIntegrable _ _
  have C:=clock_int h le_rfl Hp
  have id:wallArea a R-eng a*wallClock a R=(∫y in (0:ℝ)..wallTip a R,areaElement a y-eng a*clockElement a y):=by
    rw [wallArea,wallClock,intervalIntegral.integral_sub A (C.const_mul _),intervalIntegral.integral_const_mul]
  rw [id]
  constructor
  · exact intervalIntegral.integral_nonneg Hp (fun y hy=>(finite_diff_density h R2 hy).1)
  · have I:=intervalIntegral.integral_mono_on Hp (A.sub (C.const_mul _))
      (intervalIntegrable_const (c:=(2*sqrt R*R^4/eng a))) (fun y hy=>(finite_diff_density h R2 hy).2)
    rw [intervalIntegral.integral_const] at I
    simp only [sub_zero,smul_eq_mul] at I
    have E: sqrt R*(2*sqrt R*R^4/eng a)=2*R^5/eng a:=by
      rw [show sqrt R*(2*sqrt R*R^4/eng a)=2*(sqrt R)^2*R^4/eng a by ring,sq_sqrt (by linarith)];ring
    have U:=mul_le_mul_of_nonneg_right Y.2.2 (show 0≤2*sqrt R*R^4/eng a by positivity [eng_pos h])
    exact I.trans (E ▸ U)
theorem energy_limit:Tendsto eng (𝓝[>] critical) (𝓝 (eng critical)):=
  (show Continuous eng by unfold eng;fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
theorem clock_normalized {R:ℝ}(R2:2≤R):
    Tendsto (fun a=>wallArea a R/wallClock a R) (𝓝[>] critical) (𝓝 (eng critical)):=by
  have sub:0<1-critical^4:=by linarith [crit_fourth]
  have ep:0<eng critical:=mul_pos critical_pos (sqrt_pos.mpr sub)
  let C:=4*R^5/eng critical
  have b:∀ᶠ a in 𝓝[>] critical,eng critical/2<eng a:=
    energy_limit.eventually_const_lt (by linarith)
  have t:=wall_clock_diverges R2
  have err:Tendsto (fun a=>(wallArea a R-eng a*wallClock a R)/wallClock a R) (𝓝[>] critical) (𝓝 0):=by
    apply squeeze_zero' _ _ (show Tendsto (fun a=>C/wallClock a R) _ (𝓝 0) from tendsto_const_nhds.div_atTop t)
    · filter_upwards [Ioo_mem_nhdsGT crit_lt,t.eventually_gt_atTop 0] with a h p
      exact div_nonneg (finite_diff h R2).1 p.le
    · filter_upwards [Ioo_mem_nhdsGT crit_lt,t.eventually_gt_atTop 0,b] with a h p e
      apply div_le_div_of_nonneg_right _ p.le
      apply (finite_diff h R2).2.trans
      dsimp [C]
      apply (div_le_div_iff₀ (eng_pos h) ep).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr e.le) (show 0≤4*R^5 by positivity)]
  have j:=err.add energy_limit;simp only [zero_add] at j
  apply j.congr';filter_upwards [t.eventually_gt_atTop 0] with a p
  change (wallArea a R-eng a*wallClock a R)/wallClock a R+eng a=wallArea a R/wallClock a R
  field_simp [p.ne'] <;>ring
theorem physical_clock {R:ℝ}(R2:2≤R):
    Tendsto (fun a=>wallTime a R/wallClock a R) (𝓝[>] critical) (𝓝 1):=by
  have c:ContinuousAt tortoise critical:=(tortoise_derivative critical_pos crit_lt.ne).continuousAt
  have k:=((c.tendsto.mono_left nhdsWithin_le_nhds).sub_const (tortoise R)).div_atTop (wall_clock_diverges R2)
  have j:=k.const_add 1;simp only [add_zero] at j
  apply j.congr';filter_upwards [(wall_clock_diverges R2).eventually_gt_atTop 0] with a ha
  unfold wallTime ingoingTime;change 1+(tortoise a-tortoise R)/wallClock a R=(tortoise a+wallClock a R-tortoise R)/wallClock a R
  field_simp [ha.ne'] <;>ring
theorem genuine_growth {R:ℝ}(R2:2≤R):
    Tendsto (fun a=>bothArea a R/(2*wallTime a R)) (𝓝[>] critical)
      (𝓝 (sqrt 2/(sqrt 3*sqrt (sqrt 3)))):=by
  have c:=clock_normalized R2
  have t:=physical_clock R2
  have j:=c.div t (by norm_num : (1:ℝ)≠0)
  rw [div_one,velocity_formula] at j
  apply j.congr';filter_upwards [(wall_clock_diverges R2).eventually_gt_atTop 0,t.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with a p z
  have tp:0<wallTime a R:=(div_pos_iff_of_pos_right p).mp z
  change (wallArea a R/wallClock a R)/(wallTime a R/wallClock a R)=bothArea a R/(2*wallTime a R)
  unfold bothArea;field_simp [p.ne',tp.ne'] <;>ring
#print axioms genuine_growth
end AdS5CFT4.Moduli.HM
