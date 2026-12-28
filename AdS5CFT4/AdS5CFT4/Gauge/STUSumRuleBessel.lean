import AdS5CFT4.Gauge.ShearSpectralVacuum
/-! Split the already checked actual vacuum Bessel energy moment
into its two independent pieces. The auxiliary exact current
x²(U²−V²) has derivative 2xU²−8xV², and vanishes at both
endpoints. Thus no special-function moment table is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUSumRule
open Real Set Filter MeasureTheory AdS5CFT4.Gauge.ShearSpectral
open scoped Topology
def splitCurrent(x:ℝ):ℝ:=if x≤0 then 0 else x^2*(U x^2-V x^2)
theorem split_current_jet {x:ℝ}(xp:0<x):
    HasDerivAt splitCurrent (2*x*U x^2-8*x*V x^2) x:=by
  obtain ⟨A,B⟩:=vacuum_wave xp
  have J:=((hasDerivAt_pow 2 x).mul ((A.pow 2).sub (B.pow 2)))
  apply (J.congr_deriv (by simp only [Pi.pow_apply,Pi.sub_apply];field_simp [xp.ne'];ring)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds xp] with z hz
  simp [splitCurrent,not_le.mpr (show 0<z from hz)]
theorem split_U_integrable:IntegrableOn (fun x=>x*U x^2) (Ioi 0):=by
  apply physical_moment.1.mono'
  · have C:ContinuousOn (fun x=>x*U x^2) (Ioi 0):=fun x hx=>
      (continuousAt_id.mul ((vacuum_wave (show 0<x from hx)).1.continuousAt.pow 2)).continuousWithinAt
    exact C.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x xp
    have P:0<x:=xp
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    unfold energy
    nlinarith [mul_nonneg P.le (sq_nonneg (V x))]
theorem split_V_integrable:IntegrableOn (fun x=>x*V x^2) (Ioi 0):=by
  apply physical_moment.1.mono'
  · have C:ContinuousOn (fun x=>x*V x^2) (Ioi 0):=fun x hx=>
      (continuousAt_id.mul ((vacuum_wave (show 0<x from hx)).2.continuousAt.pow 2)).continuousWithinAt
    exact C.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x xp
    have P:0<x:=xp
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    unfold energy
    nlinarith [mul_nonneg P.le (sq_nonneg (U x))]
theorem split_ends:
    ContinuousWithinAt splitCurrent (Ici 0) 0∧Tendsto splitCurrent atTop (𝓝 0):=by
  obtain ⟨A,B⟩:=UV_vacuum
  have X:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have u:Tendsto (fun x=>x*U x) atTop (𝓝 0):=by
    have H:=(IR_K 3 2).div_const 2
    apply (by simpa using H : Tendsto (fun x=>x^3*AdS4CFT3.DistantDiskFLM.DiracBessel.bessel 2 x/2) atTop (𝓝 0)).congr
    intro x;unfold U;ring
  have v:Tendsto (fun x=>x*V x) atTop (𝓝 0):=by
    have H:=((IR_K 3 1).div_const 2).neg
    apply (by simpa using H : Tendsto (fun x=> -(x^3*AdS4CFT3.DistantDiskFLM.DiracBessel.bessel 1 x/2)) atTop (𝓝 0)).congr
    intro x;unfold V;ring
  constructor
  · rw [←Ioi_union_left,continuousWithinAt_union]
    constructor
    · change Tendsto _ _ (𝓝 (splitCurrent 0))
      rw [show splitCurrent 0=0 by simp [splitCurrent]]
      have H:=(X.pow 2).mul ((A.pow 2).sub (B.pow 2))
      norm_num at H
      apply H.congr'
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
      simp [splitCurrent,not_le.mpr (show 0<x from hx)]
    · exact continuousWithinAt_singleton
  · have H:=(u.pow 2).sub (v.pow 2)
    norm_num at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
    simp [splitCurrent,not_le.mpr xp]
    ring
theorem split_Bessel_moments:
    (∫x in Ioi (0:ℝ),x*U x^2)=8/5 ∧ (∫x in Ioi (0:ℝ),x*V x^2)=2/5:=by
  have B:IntegrableOn (fun x=>2*x*U x^2-8*x*V x^2) (Ioi 0):=by
    have E:(fun x:ℝ=>2*x*U x^2-8*x*V x^2)=(fun x=>2*(x*U x^2))-(fun x=>8*(x*V x^2)):=by funext x;simp only [Pi.sub_apply];ring
    rw [E]
    exact (split_U_integrable.const_mul 2).sub (split_V_integrable.const_mul 8)
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto split_ends.1 (fun _ hx=>split_current_jet hx) B split_ends.2
  have I: (∫x in Ioi (0:ℝ),2*x*U x^2-8*x*V x^2)=
       2*(∫x in Ioi (0:ℝ),x*U x^2)-8*(∫x in Ioi (0:ℝ),x*V x^2):=by
    have E:(fun x:ℝ=>2*x*U x^2-8*x*V x^2)=(fun x=>2*(x*U x^2)-8*(x*V x^2)):=by funext x;ring
    rw [E,integral_sub (split_U_integrable.const_mul 2) (split_V_integrable.const_mul 8),integral_const_mul,integral_const_mul]
  rw [I] at H
  simp [splitCurrent] at H
  have J: (∫x in Ioi (0:ℝ),x*energy x)=(∫x in Ioi (0:ℝ),x*U x^2)+(∫x in Ioi (0:ℝ),x*V x^2):=by
    have E:(fun x:ℝ=>x*energy x)=(fun x=>x*U x^2+x*V x^2):=by funext x;unfold energy;ring
    rw [E,integral_add split_U_integrable split_V_integrable]
  rw [physical_moment.2] at J
  constructor <;>linarith
#print axioms split_Bessel_moments
end AdS5CFT4.Gauge.STUSumRule
