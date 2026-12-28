import AdS5CFT4.Gauge.JanusAxionTransfer
/-! Actual Euclidean axion on-shell action per unwarped unit AdS4
volume and canonical source derivatives. The IIB reduction supplies
the physical factor κ=L³/(16πG5), L=1 in the preceding geometry.
The angle source uses C₀=θ/(2π). Work at fixed background dilaton
and metric: this is the quadratic spectator response, not fully
backreacted two-dilaton Janus or a complete defect two-point function.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusAxion
open AdS5CFT4.Protected.DilatonJanus Real Set MeasureTheory
open scoped Topology Interval

def action(B:Branch)(p0 κ l r:ℝ):ℝ:=
  κ/2*(∫x in -B.radius..B.radius,weight B p0 x*(deriv (profile B p0 l r) x)^2)
theorem exact_action_density(B:Branch)(p0 l r:ℝ)(hc:B.c≠0){x:ℝ}(hx:x∈B.domain):
    weight B p0 x*(deriv (profile B p0 l r) x)^2=
      (flux B p0 l r)^2*resistanceWeight B p0 x:=by
  rw [(actual_profile_jet B p0 l r hc (B.inner_to_closed hx)).deriv,
    ←reciprocal_weight B p0 hx]
  field_simp [(weight_pos B p0 hx).ne']
  <;>ring
theorem actual_on_shell(B:Branch)(p0 κ l r:ℝ)(hc:B.c≠0):
    action B p0 κ l r=κ/2*(r-l)^2/resistance B p0:=by
  have D:(-B.radius:ℝ)≤B.radius:=by linarith [B.radius_pos]
  have J:(∫x in -B.radius..B.radius,weight B p0 x*(deriv (profile B p0 l r) x)^2)=
      ∫x in -B.radius..B.radius,(flux B p0 l r)^2*resistanceWeight B p0 x:=by
    rw [intervalIntegral.integral_of_le D,intervalIntegral.integral_of_le D,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    exact exact_action_density B p0 l r hc hx
  rw [action,J,intervalIntegral.integral_const_mul]
  change κ/2*((flux B p0 l r)^2*resistance B p0)=_
  unfold flux
  field_simp [(resistance_positive B p0).ne']
  <;>ring

def stiffness(B:Branch)(p0 κ:ℝ):ℝ:=κ/resistance B p0
theorem exact_source_response(B:Branch)(p0 κ l r:ℝ)(hc:B.c≠0):
    HasDerivAt (fun u=>action B p0 κ u r) (-stiffness B p0 κ*(r-l)) l ∧
    HasDerivAt (fun u=>action B p0 κ l u) (stiffness B p0 κ*(r-l)) r:=by
  simp_rw [actual_on_shell B p0 κ _ _ hc]
  unfold stiffness
  constructor
  · have J:=(((hasDerivAt_id' l).const_sub r).pow 2).const_mul (κ/2)
    apply (J.div_const (resistance B p0)).congr_deriv
    ring
  · have J:=(((hasDerivAt_id' r).sub_const l).pow 2).const_mul (κ/2)
    apply (J.div_const (resistance B p0)).congr_deriv
    ring

theorem closed_stiffness(B:Branch)(p0 κ:ℝ)(hc:B.c≠0):
    stiffness B p0 κ=2*κ*B.c/(expDilaton B p0 (-B.radius)-expDilaton B p0 B.radius):=by
  unfold stiffness
  rw [exact_resistance B p0 hc,div_div_eq_mul_div]
  ring
theorem symmetric_resistance(B:Branch)(p0:ℝ)(hc:B.c≠0):
    resistance B p0=exp (-2*p0)*sinh (B.jump)/B.c:=by
  rw [exact_resistance B p0 hc]
  unfold expDilaton phi
  rw [B.scalar_odd,B.finite_jump_exact]
  rw [show -2*(p0+ -B.scalar B.radius)= -2*p0+2*B.scalar B.radius by ring,
    show -2*(p0+B.scalar B.radius)= -2*p0+(-2*B.scalar B.radius) by ring,exp_add,exp_add]
  rw [Real.sinh_eq,show -(2*B.scalar B.radius)= -2*B.scalar B.radius by ring]
  ring

def thetaAction(B:Branch)(p0 κ θl θr:ℝ):ℝ:=action B p0 κ (θl/(2*π)) (θr/(2*π))
theorem actual_theta_action(B:Branch)(p0 κ θl θr:ℝ)(hc:B.c≠0):
    thetaAction B p0 κ θl θr=κ*(θr-θl)^2/(8*π^2*resistance B p0):=by
  rw [thetaAction,actual_on_shell B p0 κ _ _ hc]
  field_simp [pi_pos.ne',(resistance_positive B p0).ne']
  <;>ring

/-- At fixed source jump the physical finite Euclidean coefficient
is strictly positive, as it must be for this spectator action. -/
theorem source_positive(B:Branch)(p0:ℝ){κ l r:ℝ}(hk:0<κ)(hne:l≠r)(hc:B.c≠0):
    0<action B p0 κ l r:=by
  rw [actual_on_shell B p0 κ l r hc]
  exact div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)))
    (resistance_positive B p0)
#print axioms actual_on_shell
#print axioms exact_source_response
#print axioms symmetric_resistance
#print axioms actual_theta_action
end AdS5CFT4.Gauge.JanusAxion
