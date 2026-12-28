import AdS5CFT4.Moduli.D3ShellStringGeometry

/-! The shell calibration integrates across the exact nonsmooth source
surface without assuming differentiability of the metric there.
Only the actual continuous optical integrand is needed. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.String
open Real Set MeasureTheory
open scoped Interval

theorem deficit_cont (R:ℝ){m C:ℝ}(mp:0<m):
    ContinuousOn (deficit R m) (Icc m C):=by
  have h:Continuous (fun r:ℝ↦ max R r):=continuous_const.max continuous_id
  have j:ContinuousOn (fun r:ℝ↦max R m/max R r) (Icc m C):=
    continuousOn_const.div h.continuousOn (fun r hr=>(max_pos R (mp.trans_le hr.1)).ne')
  exact continuousOn_const.sub (j.pow 4)

theorem deficit_integrable (R:ℝ){m C:ℝ}(mp:0<m)(mr:m≤C):
    IntervalIntegrable (deficit R m) volume m C:=
  (deficit_cont R mp).intervalIntegrable_of_Icc mr

theorem deficit_integral {R m C:ℝ}(mp:0<m)(mr:m≤C)(RC:R≤C):
    (∫r in m..C,deficit R m r)≥C-4*max R m/3:=by
  let M:=max R m
  have mM:m≤M:=le_max_right _ _
  have MC:M≤C:=max_le RC mr
  have Mp:0<M:=mp.trans_le mM
  have I:=deficit_integrable R mp mM
  have J:IntervalIntegrable (deficit R m) volume M C:=
    ((deficit_integrable R mp mr).mono_set (by
      rw [uIcc_of_le MC,uIcc_of_le mr]
      exact Icc_subset_Icc_left mM))
  have D:(∫r in m..M,deficit R m r)=0:=by
    rw [show (∫r in m..M,deficit R m r)=∫r in m..M,(0:ℝ) by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le mM] at hr
      have E:max R r=M:=le_antisymm (max_le (le_max_left R m) hr.2)
        (max_le_max le_rfl hr.1)
      simp [deficit,E,show max R m=M by rfl,Mp.ne'] ]
    simp
  have E:(∫r in M..C,deficit R m r)=∫r in M..C,1-(M/r)^4:=by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le MC] at hr
    exact congrArg (fun w:ℝ=>1-(M/w)^4)
      (max_eq_right ((le_max_left R m).trans hr.1))
  rw [←intervalIntegral.integral_add_adjacent_intervals I J,D,zero_add,E]
  exact SpatialCircle.String.radial_calibration_integral Mp MC

theorem branch_bound {Q R m C:ℝ}(qp:0<Q)(mp:0<m)(mr:m≤C)(RC:R≤C)
    (v:ℝ→ℝ)(vp:∀r∈Icc m C,0≤v r)
    (iv:IntervalIntegrable v volume m C)
    (ie:IntervalIntegrable (fun r=>opt Q R r (v r)) volume m C):
    (∫r in m..C,opt Q R r (v r))≥horiz Q R m*(∫r in m..C,v r)+C-4*max R m/3:=by
  have ic:=deficit_integrable R mp mr
  have h:=intervalIntegral.integral_mono_on mr ((iv.const_mul (horiz Q R m)).add ic) ie
    (fun r hr=>calibrated qp mp hr.1 (vp r hr))
  rw [intervalIntegral.integral_add (iv.const_mul _) ic,intervalIntegral.integral_const_mul] at h
  linarith [deficit_integral mp mr RC]

#print axioms deficit_integral
#print axioms branch_bound
end AdS5CFT4.Moduli.UniformShell.String
