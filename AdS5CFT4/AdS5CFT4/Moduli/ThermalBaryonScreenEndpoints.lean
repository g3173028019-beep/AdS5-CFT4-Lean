import AdS5CFT4.Moduli.ThermalBaryonScreenBranch
/-! Separately checked actual two collapsed endpoints and strictly
positive interior radius. The global compact parameter continuity
and maximum proof in ScreenMaximum is a separate pending target,
not a claimed checked existence result. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real Set MeasureTheory
open scoped Topology Interval

theorem radius_at_tip(L H:ℝ){a:ℝ}(a0:5/8<a):scaledRadius L H a (minRedshift a)=0:=by
  simp [scaledRadius,gamma_min a0]
theorem radius_at_UV(L H a:ℝ):scaledRadius L H a 1=0:=by
  norm_num [scaledRadius,branchZ]
theorem radius_inside {L H a t:ℝ}(Lp:0<L)(Hp:0<H)(a0:5/8<a)(a1:a≤1)
    (T:t∈Ioo (minRedshift a) 1):
    0<scaledRadius L H a t:=by
  have T':t∈Icc (minRedshift a) 1:=⟨T.1.le,T.2.le⟩
  have tp:=t_pos T'
  have Z:=z_range T'
  have zp:0<branchZ t:=by unfold branchZ;nlinarith [mul_pos (sub_pos.mpr T.2) (show 0<1+t by positivity)]
  have G:=gamma_range a0 a1 T'
  have C:=branchCos_pos a0 a1 T'
  have S:=cos_strict a0 T
  have gp:0<branchGamma a t:=sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr S) (show 0<1+branchCos a t by linarith)])
  let z:=branchZ t
  let g:=branchGamma a t
  have K:ContinuousOn (radiusKernel z g) (Icc 0 1):=by
    intro u U
    have D:=compact_den_pos Z G U
    apply ContinuousAt.continuousWithinAt
    unfold radiusKernel den1 den2
    fun_prop (disch:=exact mul_ne_zero (sqrt_pos.mpr D.1).ne' (sqrt_pos.mpr D.2).ne')
  have J:IntervalIntegrable (radiusKernel z g) volume 0 1:=K.intervalIntegrable_of_Icc (show (0:ℝ)≤1 by norm_num)
  have I:0<∫u in (0:ℝ)..1,radiusKernel z g u:=by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on J
    · intro u U
      have D:=compact_den_pos Z G ⟨U.1.le,U.2.le⟩
      exact div_pos (sq_pos_of_pos U.1) (mul_pos (sqrt_pos.mpr D.1) (sqrt_pos.mpr D.2))
    · norm_num
  unfold scaledRadius
  exact mul_pos (mul_pos (mul_pos (mul_pos (div_pos (sq_pos_of_pos Lp) Hp) (sqrt_pos.mpr (sqrt_pos.mpr zp))) gp) tp) I

#print axioms radius_at_tip
#print axioms radius_at_UV
#print axioms radius_inside
end AdS5CFT4.Moduli.ThermalBaryon
