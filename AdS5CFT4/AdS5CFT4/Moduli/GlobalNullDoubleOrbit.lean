import AdS5CFT4.Moduli.GlobalNullDoubleGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! An explicit real affine null orbit with nonzero S3 and S5 angular
momenta and two different positive radial turns. The chosen parameters
a,c,j specify the true bounded y=sinh²ρ orbit; E and ell3 are then
derived from its two turning values, not arbitrary fitted periods.
-/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalNull
open Real MeasureTheory Set
open scoped Interval Topology

structure Orbit where
  c : ℝ
  a : ℝ
  j : ℝ
  ap : 0<a
  ac : a<c
  jp : 0<j

def Orbit.E(O:Orbit):ℝ:=O.j*sqrt ((1+O.c)^2-O.a^2)
def Orbit.J3(O:Orbit):ℝ:=O.j*sqrt (O.c^2-O.a^2)
def Orbit.y(O:Orbit)(s:ℝ):ℝ:=O.c-O.a*cos (2*O.j*s)
def Orbit.dy(O:Orbit)(s:ℝ):ℝ:=2*O.j*O.a*sin (2*O.j*s)
def Orbit.ddy(O:Orbit)(s:ℝ):ℝ:=4*O.j^2*O.a*cos (2*O.j*s)
def Orbit.dt(O:Orbit)(s:ℝ):ℝ:=O.E/(1+O.y s)
def Orbit.dφ(O:Orbit)(s:ℝ):ℝ:=O.J3/O.y s
def Orbit.dψ(O:Orbit)(_s:ℝ):ℝ:=O.j

theorem Orbit.yp(O:Orbit)(s:ℝ):0<O.y s:=by
  unfold Orbit.y
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (2*O.j*s)) O.ap.le,O.ac]

theorem Orbit.cp(O:Orbit):0<O.c:=O.ap.trans O.ac

theorem Orbit.radial_gap(O:Orbit):0<O.c^2-O.a^2:=by
  nlinarith [mul_pos (sub_pos.mpr O.ac) (add_pos O.cp O.ap)]

theorem Orbit.time_gap(O:Orbit):0<(1+O.c)^2-O.a^2:=by
  nlinarith [O.radial_gap,O.cp]

theorem Orbit.Ep(O:Orbit):0<O.E:=mul_pos O.jp (sqrt_pos.2 O.time_gap)
theorem Orbit.J3p(O:Orbit):0<O.J3:=mul_pos O.jp (sqrt_pos.2 O.radial_gap)

theorem Orbit.Esq(O:Orbit):O.E^2=O.j^2*((1+O.c)^2-O.a^2):=by
  unfold Orbit.E;rw [mul_pow,sq_sqrt O.time_gap.le]
theorem Orbit.J3sq(O:Orbit):O.J3^2=O.j^2*(O.c^2-O.a^2):=by
  unfold Orbit.J3;rw [mul_pow,sq_sqrt O.radial_gap.le]

theorem Orbit.energy_relation(O:Orbit):
    O.E^2-O.J3^2-O.j^2=2*O.j^2*O.c:=by rw [O.Esq,O.J3sq];ring

theorem Orbit.y_jet(O:Orbit)(s:ℝ):HasDerivAt O.y (O.dy s) s:=by
  have V:=((hasDerivAt_id s).const_mul (2*O.j)).cos
  have H:=(hasDerivAt_const s O.c).fun_sub (V.const_mul O.a)
  convert H using 1
  · rfl
  · simp [Orbit.dy];ring

theorem Orbit.dy_jet(O:Orbit)(s:ℝ):HasDerivAt O.dy (O.ddy s) s:=by
  have H:=((hasDerivAt_id s).const_mul (2*O.j)).sin.const_mul (2*O.j*O.a)
  convert H using 1
  · rfl
  · simp [Orbit.ddy];ring

theorem Orbit.y_cont(O:Orbit):Continuous O.y:=by unfold Orbit.y;fun_prop
theorem Orbit.dt_cont(O:Orbit):Continuous O.dt:=by
  unfold Orbit.dt
  exact continuous_const.div (continuous_const.add O.y_cont)
    (fun s ↦ (add_pos zero_lt_one (O.yp s)).ne')
theorem Orbit.dφ_cont(O:Orbit):Continuous O.dφ:=by
  unfold Orbit.dφ
  exact continuous_const.div O.y_cont (fun s ↦ (O.yp s).ne')

def Orbit.time(O:Orbit)(s:ℝ):ℝ:=∫ t in (0:ℝ)..s,O.dt t
def Orbit.angle3(O:Orbit)(s:ℝ):ℝ:=∫ t in (0:ℝ)..s,O.dφ t
def Orbit.angle5(O:Orbit)(s:ℝ):ℝ:=O.j*s

theorem Orbit.time_jet(O:Orbit)(s:ℝ):HasDerivAt O.time (O.dt s) s:=
  intervalIntegral.integral_hasDerivAt_right (O.dt_cont.intervalIntegrable _ _)
    O.dt_cont.stronglyMeasurable.stronglyMeasurableAtFilter O.dt_cont.continuousAt
theorem Orbit.angle3_jet(O:Orbit)(s:ℝ):HasDerivAt O.angle3 (O.dφ s) s:=
  intervalIntegral.integral_hasDerivAt_right (O.dφ_cont.intervalIntegrable _ _)
    O.dφ_cont.stronglyMeasurable.stronglyMeasurableAtFilter O.dφ_cont.continuousAt
theorem Orbit.angle5_jet(O:Orbit)(s:ℝ):HasDerivAt O.angle5 (O.dψ s) s:=by
  simpa [Orbit.angle5,Orbit.dψ] using! (hasDerivAt_id s).const_mul O.j

theorem Orbit.true_energy(O:Orbit)(s:ℝ):energy (O.y s) (O.dt s)=O.E:=by
  unfold energy Orbit.dt
  field_simp [(show 1+O.y s≠0 by positivity [O.yp s])]
theorem Orbit.true_J3(O:Orbit)(s:ℝ):spin3 (O.y s) (O.dφ s)=O.J3:=by
  unfold spin3 Orbit.dφ
  field_simp [(O.yp s).ne']
theorem Orbit.true_J5(O:Orbit)(s:ℝ):spin5 (O.dψ s)=O.j:=rfl

theorem Orbit.radial_constraint(O:Orbit)(s:ℝ):
    O.dy s^2=4*(O.y s*O.E^2-(1+O.y s)*O.J3^2-O.y s*(1+O.y s)*O.j^2):=by
  rw [O.Esq,O.J3sq]
  unfold Orbit.y Orbit.dy
  linear_combination 4*O.j^2*O.a^2*(sin_sq_add_cos_sq (2*O.j*s))

/-- The full metric's radial/two angular kinetic terms satisfy the
literal null constraint at every affine parameter. -/
theorem Orbit.null_action(O:Orbit)(s:ℝ):lag (O.y s) (O.dt s) (O.dy s) (O.dφ s) (O.dψ s)=0:=by
  unfold lag Orbit.dt Orbit.dφ Orbit.dψ
  rw [O.radial_constraint]
  field_simp [(O.yp s).ne',(show 1+O.y s≠0 by positivity [O.yp s])] <;>ring

theorem Orbit.radial_accel_identity(O:Orbit)(s:ℝ):
    O.ddy s=2*(O.E^2-O.J3^2-O.j^2)-4*O.j^2*O.y s:=by
  rw [O.energy_relation]
  unfold Orbit.ddy Orbit.y
  ring

theorem Orbit.positive_future(O:Orbit)(s:ℝ):0<O.dt s:=div_pos O.Ep (by positivity [O.yp s])

theorem Orbit.actual_energy_conserved(O:Orbit)(s:ℝ):
    HasDerivAt (fun t↦energy (O.y t) (O.dt t)) 0 s:=by
  simp_rw [O.true_energy];exact hasDerivAt_const _ _
theorem Orbit.actual_spin3_conserved(O:Orbit)(s:ℝ):
    HasDerivAt (fun t↦spin3 (O.y t) (O.dφ t)) 0 s:=by
  simp_rw [O.true_J3];exact hasDerivAt_const _ _
theorem Orbit.actual_spin5_conserved(O:Orbit)(s:ℝ):
    HasDerivAt (fun t↦spin5 (O.dψ t)) 0 s:=by
  simp_rw [O.true_J5];exact hasDerivAt_const _ _

/-- Actual radial conjugate momentum derivative equals the radial
Euler--Lagrange force from the independently varied original action. -/
theorem Orbit.radial_EL(O:Orbit)(s:ℝ):
    HasDerivAt (fun t↦radialP (O.y t) (O.dy t))
      (radialForce (O.y s) (O.dt s) (O.dy s) (O.dφ s)) s:=by
  have Q:=(radial_coeff_jet (O.yp s)).comp s (O.y_jet s)
  have H:=(O.dy_jet s).mul Q
  convert H using 1
  · funext t
    change O.dy t/(4*O.y t*(1+O.y t))=O.dy t*(1/(4*O.y t*(1+O.y t)))
    ring
  · unfold radialForce Orbit.dt Orbit.dφ
    simp only [Function.comp_apply]
    have C:O.dy s*(-(1+2*O.y s)/(4*O.y s^2*(1+O.y s)^2)*O.dy s)=
      -(1+2*O.y s)*O.dy s^2/(4*O.y s^2*(1+O.y s)^2) := by ring
    rw [C,O.radial_accel_identity,O.radial_constraint]
    field_simp [(O.yp s).ne',(show 1+O.y s≠0 by positivity [O.yp s])] <;>ring

theorem Orbit.turn_lower(O:Orbit):O.y 0=O.c-O.a ∧ O.dy 0=0:=by simp [Orbit.y,Orbit.dy]
theorem Orbit.turn_upper(O:Orbit):
    O.y (π/(2*O.j))=O.c+O.a ∧ O.dy (π/(2*O.j))=0:=by
  have E:2*O.j*(π/(2*O.j))=π:=by field_simp [O.jp.ne']
  simp [Orbit.y,Orbit.dy,E]

#print axioms Orbit.null_action
#print axioms Orbit.radial_EL
#print axioms Orbit.actual_energy_conserved
#print axioms Orbit.turn_upper
end AdS5CFT4.Moduli.GlobalNull
