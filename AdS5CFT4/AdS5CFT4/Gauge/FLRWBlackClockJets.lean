import AdS5CFT4.Gauge.FLRWBlackMetric
/-! The black FLRW static-time one-form uses actual derivatives of
the same positive square-root FG scale. The radial and lapse
second-jet identities below control its integrability in a regular
exterior patch; no horizon-crossing assumptions are made. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real Filter
open scoped Topology

def staticSlope(μ r:ℝ):ℝ:=2*r+2*μ/r^3

theorem static_lapse_jet(μ:ℝ){r:ℝ}(rn:r≠0):HasDerivAt (staticLapse μ) (staticSlope μ r) r:=by
  unfold staticLapse staticSlope
  have A:=(hasDerivAt_id' r).pow 2
  apply (A.fun_sub ((hasDerivAt_const r μ).fun_div A (pow_ne_zero _ rn))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [rn] <;>ring

theorem actual_blackScale_z {μ a v z:ℝ}(pos:0<scaleSq μ a v z):
    HasDerivAt (blackScale μ a v) ((-v^2*z+4*quarticCoeff μ a v*z^3)/(2*blackScale μ a v z)) z:=
  (scaleSq_z_jet μ a v z).sqrt pos.ne'

def blackNumeratorZ(μ a v w z:ℝ):ℝ:=
  -w*z+4*(v^2*w/(8*a^2)-quarticCoeff μ a v/a)*z^3

theorem actual_numerator_z(μ a v w z:ℝ):
    HasDerivAt (blackNumerator μ a v w) (blackNumeratorZ μ a v w z) z:=by
  unfold blackNumerator blackNumeratorZ
  have A:=(((hasDerivAt_id' z).pow 2).const_mul w).div_const 2
  have B:=((hasDerivAt_id' z).pow 4).const_mul (v^2*w/(8*a^2)-quarticCoeff μ a v/a)
  apply (((hasDerivAt_const z a).fun_sub A).fun_add B).congr_deriv
  ring

theorem actual_blackLapse_z {μ a v w z:ℝ}(pos:0<scaleSq μ a v z):
    HasDerivAt (blackLapse μ a v w)
      ((blackNumeratorZ μ a v w z*blackScale μ a v z-
        blackNumerator μ a v w z*((-v^2*z+4*quarticCoeff μ a v*z^3)/(2*blackScale μ a v z)))/
        (blackScale μ a v z)^2) z:=by
  exact (actual_numerator_z μ a v w z).fun_div (actual_blackScale_z pos) (blackScale_pos pos).ne'

theorem differentiable_radialJet {μ a v z:ℝ}(pos:0<scaleSq μ a v z)(zn:z≠0):
    DifferentiableAt ℝ (blackRadialJet μ a v) z:=by
  unfold blackRadialJet
  exact (((differentiableAt_id.pow 4).const_mul (quarticCoeff μ a v)).const_add (-a^2)).div
    ((differentiableAt_id.pow 2).mul (actual_blackScale_z pos).differentiableAt)
    (mul_ne_zero (pow_ne_zero _ zn) (blackScale_pos pos).ne')

theorem actual_radial_second {μ a v z:ℝ}(ap:a≠0)(zn:z≠0)(pos:0<scaleSq μ a v z)
    (rn:blackRadialJet μ a v z≠0):
    deriv (blackRadialJet μ a v) z=staticSlope μ (blackRadius μ a v z)/(2*z^2)-blackRadialJet μ a v z/z:=by
  have C:ContinuousAt (scaleSq μ a v) z:=by unfold scaleSq;fun_prop
  have h:∀ᶠ q:ℝ in 𝓝 z,0<scaleSq μ a v q:=continuousAt_const.eventually_lt C pos
  have hn:∀ᶠ q:ℝ in 𝓝 z,q≠0:=continuousAt_id.eventually_ne zn
  have E:(fun q=>blackRadialJet μ a v q^2)=ᶠ[𝓝 z]
      (fun q=>(staticLapse μ (blackRadius μ a v q)+v^2)/q^2):=by
    filter_upwards [h,hn] with q pq nq
    exact radial_square_identity ap nq pq
  have D:HasDerivAt (fun q=>blackRadialJet μ a v q^2)
      (2*blackRadialJet μ a v z*deriv (blackRadialJet μ a v) z) z:=by
    have Q:=(differentiable_radialJet pos zn).hasDerivAt.pow 2
    change HasDerivAt (fun q=>blackRadialJet μ a v q^2) _ z at Q
    simpa using Q
  have bn:blackRadius μ a v z≠0:=div_ne_zero (blackScale_pos pos).ne' zn
  have F:HasDerivAt (fun q=>staticLapse μ (blackRadius μ a v q))
      (staticSlope μ (blackRadius μ a v z)*blackRadialJet μ a v z) z:=
    (static_lapse_jet μ bn).comp z (actual_blackRadius_z pos zn)
  have Q:=((F.add_const (v^2)).fun_div ((hasDerivAt_id' z).pow 2) (pow_ne_zero _ zn))
  have K:=D.deriv.symm.trans (E.deriv_eq.trans Q.deriv)
  have P:=radial_square_identity ap zn pos
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num:2≠(0:ℝ)) rn))
  rw [show (2*blackRadialJet μ a v z)*deriv (blackRadialJet μ a v) z=2*blackRadialJet μ a v z*deriv (blackRadialJet μ a v) z by rfl]
  simp only [Pi.pow_apply] at K
  field_simp [zn] at P
  rw [K,←P]
  field_simp [zn] <;>ring

theorem actual_lapse_radial_relation {μ a v w z:ℝ}(ap:a≠0)(zn:z≠0)(pos:0<scaleSq μ a v z):
    blackRadialJet μ a v z*(deriv (blackLapse μ a v w) z-blackLapse μ a v w z/z)=
      blackLapse μ a v w z*staticSlope μ (blackRadius μ a v z)/(2*z^2)+w/z:=by
  rw [(actual_blackLapse_z pos).deriv]
  have sn:=blackScale_pos pos
  unfold blackRadialJet blackLapse staticSlope blackRadius
  field_simp [zn,sn.ne']
  simp only [show blackScale μ a v z^4=(blackScale μ a v z^2)^2 by ring,
    show blackScale μ a v z^6=(blackScale μ a v z^2)^3 by ring,blackScale_sq pos]
  unfold scaleSq blackNumerator blackNumeratorZ quarticCoeff
  field_simp [ap]
  ring

#print axioms actual_radial_second
#print axioms actual_lapse_radial_relation
end AdS5CFT4.Gauge.FLRW
