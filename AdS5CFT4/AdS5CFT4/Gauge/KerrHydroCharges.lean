import AdS5CFT4.Gauge.KerrHydroConstitutive
/-! Independent sphere-integrated thermal stress comparison to the
previous AMD charge input at L=1 (Dias–Horowitz–Santos 1105.4167 eq. 2.23; explicit right sides, to avoid a 45-module cold-cache closure), and actual multilinear curvature
contraction in the verified round product frame. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHydro
open Real Finset
open scoped BigOperators
open AdS5CFT4.Moduli.EqualSpin
def axisT(i:Fin 4):Tangent:=fun j=>if i=j then 1 else 0
theorem measured_energy(m b G:ℝ):
    thermalStress m b G (axisT 0) (axisT 0)=m*(3+b^2)/(16*π*G):=by
  rw [stress_difference]
  norm_num [axisT,background,oneform,a]
  ring
theorem measured_hopf_momentum(m b G:ℝ):
    -thermalStress m b G (axisT 0) (axisT 1)=m*b/(4*π*G):=by
  rw [stress_difference]
  norm_num [axisT,background,oneform,a]
  ring
theorem actual_equality_AMD(mh w G:ℝ):
    2*π^2*thermalStress (mass mh w) (spin mh w) G (axisT 0) (axisT 0)=π/(8*G)*mass mh w*(3+(spin mh w)^2) ∧
    2*π^2*(-thermalStress (mass mh w) (spin mh w) G (axisT 0) (axisT 1))=π/(8*G)*4*mass mh w*spin mh w:=by
  rw [measured_energy,measured_hopf_momentum]
  constructor <;> by_cases H:G=0
  all_goals try simp [H]
  all_goals field_simp [H,Real.pi_ne_zero] <;>ring
theorem actual_multilinear_curvature(v w x y:Tangent):
    (∑i:Fin 3,∑j:Fin 3,∑k:Fin 3,∑l:Fin 3,
      v l.succ*w k.succ*x i.succ*y j.succ*roundR i j k l)=riemann v w x y:=by
  simp_rw [roundR_actual]
  simp [Fin.sum_univ_three,riemann,spatial]
  ring
theorem actual_ricci_trace(v w:Tangent):
    (∑k:Fin 3,riemann (axisT k.succ) v (axisT k.succ) w)=ricci v w:=by
  norm_num [Fin.sum_univ_three,riemann,ricci,spatial,axisT]
  ring
theorem physical_gamma {u w:ℝ}(hu:0<u)(he:0<nonext u w):
    let b:=spin u w
    let g:=1/sqrt (1-b^2)
    g^2*(1-b^2)=1:=by
  dsimp
  have H:0<1-spin u w^2:=sub_pos.mpr (spin_subAdS hu he)
  rw [div_pow,Real.sq_sqrt H.le,one_pow]
  field_simp [H.ne']
#print axioms actual_equality_AMD
#print axioms actual_multilinear_curvature
end AdS5CFT4.Gauge.KerrHydro
