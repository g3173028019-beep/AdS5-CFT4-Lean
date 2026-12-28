import AdS5CFT4.Moduli.D3ShellStripProfile

/-! Comparison with the actual coincident D3 point-stack throat (R=0).
The same regular branch parameter gives the scale dependence of the
pure AdS5 wrapped strip, without imposing an independently defined
width. Fixed positive UV cutoff allows unbounded connected widths as
the turning radius approaches zero. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Strip
open Real Set MeasureTheory
open scoped Interval Topology

theorem point_weight {Q r:ℝ}(qp:0<Q)(rp:0<r):
    weight Q 0 r=r^3*sqrt Q:=by
  rw [weight_formula qp rp,max_eq_right rp.le]
  field_simp [rp.ne'] <;> ring

theorem point_ratio {Q m t:ℝ}(qp:0<Q)(mp:0<m):
    weight Q 0 (radial m t)/weight Q 0 m=(1+t^2)^3:=by
  have rp:0<radial m t:=by unfold radial;positivity
  rw [point_weight qp rp,point_weight qp mp]
  unfold radial
  field_simp [mp.ne',(sqrt_pos.2 qp).ne'] <;>ring

theorem point_velocity_scale {Q m t:ℝ}(qp:0<Q)(mp:0<m)(tp:0<t):
    regVelocity Q 0 m t=(sqrt Q/m)*regVelocity 1 0 1 t:=by
  have rp:0<radial m t:=mp.trans (radial_gt mp tp)
  have sp:0<radial 1 t:=(by norm_num:0<(1:ℝ)).trans (radial_gt (by norm_num) tp)
  have D:(1+t^2)*t≤sqrt ((weight Q 0 (radial m t)/weight Q 0 m)^2-1):=
    denominator_bound qp mp tp
  rw [point_ratio qp mp] at D
  have Dp:0<sqrt (((1+t^2)^3)^2-1):=(by positivity:0<(1+t^2)*t).trans_le D
  unfold regVelocity slope
  rw [point_ratio qp mp,point_ratio (by norm_num:0<(1:ℝ)) (by norm_num:0<(1:ℝ)),
    sqrtWarp qp,sqrtWarp (by norm_num:0<(1:ℝ)),max_eq_right rp.le,max_eq_right sp.le,sqrt_one]
  unfold radial
  field_simp [mp.ne',Dp.ne',show 1+t^2≠0 by positivity]
  <;>ring

def pointConstant:ℝ:=halfWidth 1 0 1 1

theorem point_constant_pos:0<pointConstant:=by
  have int:=velocity_integrable (R:=0) (Q:=1) (m:=1) (b:=1) (by norm_num) (by norm_num) (by norm_num)
  have C:ContinuousOn (regVelocity 1 0 1) (Icc (1/2) 1):=by
    intro t ht
    exact (velocity_cont_at (by norm_num) (by norm_num) (by linarith [ht.1])).continuousWithinAt
  have pos:0<∫t in (1/2:ℝ)..1,regVelocity 1 0 1 t:=by
    apply intervalIntegral.integral_pos (by norm_num) C
    · intro t ht
      exact regVelocity_nonneg (by norm_num) (by norm_num) (by linarith [ht.1])
    · refine ⟨1,by norm_num,?_⟩
      unfold regVelocity
      exact mul_pos (by norm_num) (slope_pos (by norm_num) (by norm_num) (radial_gt (by norm_num) (by norm_num)))
  have h:=intervalIntegral.integral_mono_interval (f:=regVelocity 1 0 1) (c:=0) (d:=1)
    (by norm_num:0≤(1/2:ℝ)) (by norm_num: (1/2:ℝ)≤1) le_rfl
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
      exact regVelocity_nonneg (by norm_num) (by norm_num) ht.1) int
  exact pos.trans_le h

theorem point_width_scale {Q m:ℝ}(qp:0<Q)(mp:0<m):
    halfWidth Q 0 m 1=(sqrt Q/m)*pointConstant:=by
  unfold halfWidth pointConstant halfWidth
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  exact point_velocity_scale qp mp ht.1

theorem point_arbitrary_width {Q C:ℝ}(qp:0<Q)(Cp:0<C)(W:ℝ)(Wp:0<W):
    ∃m b:ℝ,0<m ∧ 1≤b ∧ radial m b=C ∧ W<halfWidth Q 0 m b:=by
  let m:=min (C/2) (sqrt Q*pointConstant/(2*W))
  have mp:0<m:=lt_min (by positivity) (by positivity [point_constant_pos])
  have mC:m≤C/2:=min_le_left _ _
  have mW:m≤sqrt Q*pointConstant/(2*W):=min_le_right _ _
  let b:=sqrt (C/m-1)
  have E:2≤C/m:=(le_div_iff₀ mp).mpr (by linarith)
  have b1:1≤b:=by
    change 1≤sqrt (C/m-1)
    rw [←sqrt_one]
    exact sqrt_le_sqrt (by linarith)
  have bp:0<b:=zero_lt_one.trans_le b1
  have eq:radial m b=C:=by
    unfold radial b
    rw [sq_sqrt (by linarith)]
    field_simp [mp.ne'] <;>ring
  have J:=intervalIntegral.integral_mono_interval (f:=regVelocity Q 0 m) (c:=0) (d:=b)
    le_rfl zero_le_one b1
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
      exact regVelocity_nonneg qp mp ht.1)
    (velocity_integrable qp mp bp.le)
  have K:2*W*m≤sqrt Q*pointConstant:=by
    have K: m*(2*W)≤sqrt Q*pointConstant:=(le_div_iff₀ (by positivity)).mp mW
    linarith
  have L:W<sqrt Q/m*pointConstant:=by
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ mp).mpr
    nlinarith only [K,mul_pos Wp mp]
  refine ⟨m,b,mp,b1,eq,?_⟩
  rw [←point_width_scale qp mp] at L
  exact L.trans_le J

#print axioms point_width_scale
#print axioms point_arbitrary_width
end AdS5CFT4.Moduli.UniformShell.Strip
