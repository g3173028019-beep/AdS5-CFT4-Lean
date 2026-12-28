import AdS5CFT4.Localization.NearBPSCuspAntipodal
/-! The finite-effective-coupling planar layer is genuinely different
from substituting the fixed-angle leading strong formula. The strict
difference follows from the original continuous semicircle probability
measure (its endpoint is not a point mass). -/
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace AdS5CFT4.Localization.NearBPSCusp
lemma planar_derivative_strict(L:ℝ):planarDerivative L<planarL L:=by
  let f:ℝ→ℝ:=fun y↦sqrt (4-y^2)*exp (L/2*y)*(1-y/2)
  have P:0<∫y in (-2:ℝ)..2,f y:=by
    apply intervalIntegral.integral_pos (by norm_num)
    · unfold f;fun_prop
    · intro y Y
      unfold f
      have Z:0≤1-y/2:=by linarith [Y.2]
      positivity
    · refine ⟨0,by norm_num,?_⟩
      norm_num [f]
  have E:planarL L-planarDerivative L=(1/(2*π))*(∫y in (-2:ℝ)..2,f y):=by
    unfold planarL planarDerivative semicircle
    rw [←mul_sub,←intervalIntegral.integral_sub]
    · congr 1
      apply intervalIntegral.integral_congr
      intro y _
      unfold f
      ring
    all_goals apply Continuous.intervalIntegrable;fun_prop
  have Z:=mul_pos (by positivity : 0<(1/(2*π):ℝ)) P
  linarith
lemma planar_response_value {lam:ℝ}(L:0<lam):
    circleResponse (fun s↦besselRatio (s/4)) lam=
      sqrt lam/(4*π^2)*(planarDerivative (sqrt lam)/planarL (sqrt lam)):=by
  have E:(fun l↦log (besselRatio (l/4))) =ᶠ[𝓝 lam]
      ((fun v↦log (planarL v)) ∘ Real.sqrt):=by
    filter_upwards [lt_mem_nhds L] with l H
    simp only [Function.comp_apply,planarL,semicircle_laplace]
    rw [div_pow,Real.sq_sqrt H.le]
    norm_num
  have J:=((planarL_deriv (sqrt lam)).log (planarL_pos (sqrt lam)).ne')
  rw [circleResponse,E.deriv_eq,(J.comp lam (Real.hasDerivAt_sqrt L.ne')).deriv]
  field_simp [pi_ne_zero,(planarL_pos (sqrt lam)).ne',show sqrt lam≠0 by positivity]
  ring_nf
  rw [sq_sqrt L.le]
  <;>ring
theorem strict_finite_layer{L:ℝ}(L0:0<L):
    2*π/L*circleResponse (fun s↦besselRatio (s/4)) L<1/(2*π*sqrt L):=by
  have B:circleResponse (fun s↦besselRatio (s/4)) L<sqrt L/(4*π^2):=by
    rw [planar_response_value L0]
    simpa using mul_lt_mul_of_pos_left
      ((div_lt_one (planarL_pos (sqrt L))).2 (planar_derivative_strict (sqrt L)))
      (show 0<sqrt L/(4*π^2) by positivity)
  have X:=mul_lt_mul_of_pos_left B (show 0<2*π/L by positivity)
  calc
    _<2*π/L*(sqrt L/(4*π^2)):=X
    _=_:=by
      field_simp [L0.ne',pi_ne_zero,show sqrt L≠0 by positivity]
      rw [sq_sqrt L0.le]
      <;>ring
theorem substituted_strong_limit{L:ℝ}(L0:0<L):
    Tendsto (fun lam:ℝ↦
      (layerAngle lam L*sqrt lam/(2*π^2*sqrt (factor (layerAngle lam L))))/lam)
      atTop (𝓝 (1/(2*π*sqrt L))):=by
  have J: Tendsto (fun lam:ℝ↦layerAngle lam L/(2*π^2*sqrt L)) atTop
      (𝓝 (π/(2*π^2*sqrt L))):=(angle_limit L).div_const _
  have E:π/(2*π^2*sqrt L)=1/(2*π*sqrt L):=by
    field_simp [pi_ne_zero,show sqrt L≠0 by positivity]
  rw [E] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop L] with lam A
  have P:=L0.trans A
  rw [layer_factor P A.le,Real.sqrt_div L0.le]
  field_simp [P.ne',pi_ne_zero,show sqrt L≠0 by positivity,show sqrt lam≠0 by positivity]
  ring_nf
  rw [sq_sqrt P.le]
  <;>ring
/-- On every specified finite positive effective Λ, the normalized
difference has a strictly negative limit. This is an explicit failure
of substituting the fixed-angle strong coefficient on the layer. -/
theorem nonuniform_layer{L:ℝ}(L0:0<L):
    ∃c:ℝ,c<0 ∧ Tendsto (fun lam:ℝ↦
        planarH lam (layerAngle lam L)/lam-
          (layerAngle lam L*sqrt lam/(2*π^2*sqrt (factor (layerAngle lam L))))/lam)
        atTop (𝓝 c):=by
  refine ⟨_,sub_neg.2 (strict_finite_layer L0),?_⟩
  exact (layer_planar L0).sub (substituted_strong_limit L0)
#print axioms strict_finite_layer
#print axioms nonuniform_layer
end AdS5CFT4.Localization.NearBPSCusp
