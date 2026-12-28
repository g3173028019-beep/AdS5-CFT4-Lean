import AdS5CFT4.Moduli.D3ThermalProbeMotion
/-! Exact velocity Hessian and conserved static-time Hamiltonian readout
of the original moving probe, after the verified total derivative.
The energy accessible radial set is derived from the genuine DBI square
root, not from an inserted nonrelativistic potential. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter Set
open scoped Topology

theorem speed_sq {L H R u:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(ht:|u|<Black.lapse L H R):
    0<speedFactor L H R u∧speedFactor L H R u^2=1-(u/Black.lapse L H R)^2∧speedFactor L H R u≤1:=by
  have fp:=exterior_lapse_pos lp hp hr
  have q:|u/Black.lapse L H R|<1:=by rw [abs_div,abs_of_pos fp];exact (div_lt_one fp).mpr ht
  have v:(u/Black.lapse L H R)^2<1:=by nlinarith [abs_nonneg (u/Black.lapse L H R),sq_abs (u/Black.lapse L H R)]
  have hp':0<1-(u/Black.lapse L H R)^2:=sub_pos.mpr v
  unfold speedFactor
  refine ⟨sqrt_pos.mpr hp',sq_sqrt hp'.le,?_⟩
  rw [sqrt_le_iff]
  exact ⟨by norm_num,by nlinarith [sq_nonneg (u/Black.lapse L H R)]⟩

theorem rest_pos {T L H R:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(hr:H<R):0<restFactor T L H R:=by
  unfold restFactor
  positivity [hp.trans hr,w_pos hp hr]

theorem speed_deriv {L H R u:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(ht:|u|<Black.lapse L H R):
    HasDerivAt (speedFactor L H R) (-u/(Black.lapse L H R)^2/speedFactor L H R u) u:=by
  have fp:=exterior_lapse_pos lp hp hr
  obtain ⟨qp,qs,_⟩:=speed_sq lp hp hr ht
  have h:0<1-(u/Black.lapse L H R)^2:=by nlinarith
  unfold speedFactor
  apply (((((hasDerivAt_id u).div_const (Black.lapse L H R)).pow 2).const_sub 1).sqrt h.ne').congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq,Pi.pow_apply]
  change -(2*(u/Black.lapse L H R)*(1/Black.lapse L H R))/(2*speedFactor L H R u)=
    -u/(Black.lapse L H R)^2/speedFactor L H R u
  field_simp [fp.ne',qp.ne'] <;>ring

def canonicalMomentum(T L H R u:ℝ):ℝ:=restFactor T L H R*u/((Black.lapse L H R)^2*speedFactor L H R u)

theorem actual_velocity_variation {L H R u:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(ht:|u|<Black.lapse L H R)(T:ℝ):
    HasDerivAt (staticGaugeMotion T L H R) (canonicalMomentum T L H R u) u:=by
  unfold staticGaugeMotion canonicalMomentum
  apply (((speed_deriv lp hp hr ht).const_mul (-restFactor T L H R)).add_const (potentialOffset T L H R)).congr_deriv
  have qp:0<speedFactor L H R u:=(speed_sq lp hp hr ht).1
  have fp:=exterior_lapse_pos lp hp hr
  field_simp [fp.ne',qp.ne']
  <;>ring

theorem actual_velocity_hessian {L H R u T:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(hr:H<R)(ht:|u|<Black.lapse L H R):
    HasDerivAt (canonicalMomentum T L H R)
      (restFactor T L H R/((Black.lapse L H R)^2*speedFactor L H R u^3)) u:=by
  obtain ⟨qp,qs,_⟩:=speed_sq lp hp hr ht
  have fp:=exterior_lapse_pos lp hp hr
  unfold canonicalMomentum
  apply ((((hasDerivAt_id u).const_mul (restFactor T L H R)).div
    ((speed_deriv lp hp hr ht).const_mul ((Black.lapse L H R)^2)) (by positivity)).congr_deriv)
  simp only [id_eq]
  field_simp [fp.ne'] at qs
  field_simp [fp.ne',qp.ne']
  linear_combination (restFactor T L H R)*qs

def energy(T L H R u:ℝ):ℝ:=u*canonicalMomentum T L H R u-staticGaugeMotion T L H R u

theorem true_energy {L H R u:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(ht:|u|<Black.lapse L H R)(T:ℝ):
    energy T L H R u=restFactor T L H R/speedFactor L H R u-potentialOffset T L H R:=by
  obtain ⟨qp,qs,_⟩:=speed_sq lp hp hr ht
  have fp:=exterior_lapse_pos lp hp hr
  unfold energy canonicalMomentum staticGaugeMotion
  field_simp [fp.ne',qp.ne'] at qs ⊢
  linear_combination restFactor T L H R*qs

theorem energy_bound {T L H R u:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(hr:H<R)(ht:|u|<Black.lapse L H R):
    staticFree T L H R≤energy T L H R u∧
    (staticFree T L H R=energy T L H R u↔u=0):=by
  obtain ⟨qp,qs,q1⟩:=speed_sq lp hp hr ht
  have A:=rest_pos tp lp hp hr
  have fp:=exterior_lapse_pos lp hp hr
  rw [true_energy lp hp hr ht,←rest_energy lp hp hr T]
  constructor
  · apply sub_le_sub_right
    exact (le_div_iff₀ qp).mpr (by nlinarith)
  · rw [sub_left_inj,eq_div_iff qp.ne']
    constructor
    · intro h
      have q: speedFactor L H R u=1:=by nlinarith
      rw [q] at qs
      have e:(u/Black.lapse L H R)^2=0:=by linarith
      exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp e)).resolve_right fp.ne'
    · intro h
      subst u
      simp [speedFactor]

theorem true_gauge_energy {L H R u:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(ht:|u|<Black.lapse L H R)(T:ℝ):
    u*deriv (originalMotion T L H R) u-originalMotion T L H R u=energy T L H R u:=by
  have ev:originalMotion T L H R=ᶠ[𝓝 u](fun z=>staticGaugeMotion T L H R z+T*R^2/L^2*z):=by
    have h:Continuous (fun z:ℝ=>|z|):=continuous_abs
    filter_upwards [(h.continuousAt (x:=u)).eventually_lt continuousAt_const ht] with z hz
    exact physical_motion_action lp hp hr hz T
  have d:=((actual_velocity_variation lp hp hr ht T).add ((hasDerivAt_id u).const_mul (T*R^2/L^2))).congr_of_eventuallyEq ev
  rw [d.deriv,physical_motion_action lp hp hr ht,energy]
  ring
#print axioms actual_velocity_hessian
#print axioms energy_bound
#print axioms true_gauge_energy
end AdS5CFT4.Moduli.ThermalProbe
