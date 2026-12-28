import AdS5CFT4.Localization.UnequalDefectRotationWard
import AdS5CFT4.Localization.UnequalDefectBesselDictionary
/-! Independent physical charge-one normalized bulk-line overlap.
The selected R Ward identity makes b_{J,1}=J a_J/(π√(2B)).
The actual planar B measurement and mode ratios are independently
positive, giving an exact all-coupling product and both strong orders.
This is not the outside-path K=2 operator of Eq.(5.30). -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect
open WilsonGenus

def planarB(x:ℝ):ℝ:=circleResponse (fun u↦besselRatio (u/4)) (4*x^2)
def measuredLineOne(j:ℕ)(x:ℝ):ℝ:=(j:ℝ)*onepoint j x/(π*√(2*planarB x))

lemma slope_pos {x:ℝ}(X:0<x):0<besselSlope (x^2):=by
  change 0<∑' k:ℕ,ChiralBesselRecurrence.a 2 k (x^2)
  apply (ChiralBesselRecurrence.summable_a 2 (sq_nonneg x)).tsum_pos (fun k=>by unfold ChiralBesselRecurrence.a;positivity) 0
  norm_num [ChiralBesselRecurrence.a]
lemma mode_two_pos {x:ℝ}(X:0<x):0<modeRatio 2 x:=by
  rw [mode_two X]
  exact div_pos (mul_pos X (slope_pos X)) (ratio_den (sq_nonneg x))
lemma B_from_mode {x:ℝ}(X:0<x):planarB x=x*modeRatio 2 x/(2*π^2):=by
  unfold planarB
  rw [response_value X,mode_two X]
  ring
lemma planarB_pos {x:ℝ}(X:0<x):0<planarB x:=by
  rw [B_from_mode X]
  exact div_pos (mul_pos X (mode_two_pos X)) (by positivity)

theorem exact_two_three_charge_one {x:ℝ}(X:0<x):
    measuredLineOne 2 x*measuredLineOne 3 x=3*√3/2*x*modeRatio 3 x:=by
  have B:0<planarB x:=planarB_pos X
  calc measuredLineOne 2 x*measuredLineOne 3 x=
      6*(onepoint 2 x*onepoint 3 x)/(π^2*(√(2*planarB x))^2):=by
        unfold measuredLineOne;norm_num;ring
    _=6*(onepoint 2 x*onepoint 3 x)/(π^2*(2*planarB x)):=by
      rw [Real.sq_sqrt (by positivity)]
    _=_:=by
      rw [two_point_product,B_from_mode X]
      field_simp [pi_ne_zero,X.ne',(mode_two_pos X).ne']
      ring

theorem strong_two_three_charge_one:
    Tendsto (fun x:ℝ =>measuredLineOne 2 x*measuredLineOne 3 x/(2*√3*x)) atTop (𝓝 (3/4)):=by
  have T:=(read_ratio 3 (all_mode_correction 2)).const_mul (3/4)
  simp only [mul_one] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  rw [exact_two_three_charge_one X]
  field_simp [X.ne',show √(3:ℝ)≠0 by positivity] <;> ring

theorem first_correction_charge_one:
    Tendsto (fun x:ℝ =>measuredLineOne 2 x*measuredLineOne 3 x-(3*√3/2)*x)
      atTop (𝓝 (-3*√3)):=by
  have T:=(all_mode_correction 2).const_mul (3*√3/2)
  norm_num at T
  rw [←neg_mul] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  rw [exact_two_three_charge_one X]
  ring

#print axioms exact_two_three_charge_one
#print axioms strong_two_three_charge_one
#print axioms first_correction_charge_one
end AdS5CFT4.Localization.UnequalDefect
