import AdS5CFT4.Gauge.STUIncoherentMatrix
/-! Independent thermodynamic coherent momentum weight from the actual
constant static Maxwell flux, with the full normalized boundary charge
rather than charge-to-entropy coordinates. The current J has the
physical sign opposite the radial canonical momentum. Real positive
Drude weight here is its coefficient in iD/ω. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators
def drude(Q:Charge)(G:ℝ)(i j:Fin 3):ℝ:=sqrt (Q i)*sqrt (Q j)/(16*π*G)
theorem boundary_charge {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    boundaryDensity Q 1 G h i=2*sqrt (horizonM Q h)*sqrt (Q i)/(16*π*G):=by
  unfold boundaryDensity common stateCharge j0
  rw [sqrt_mul (horizonM_pos hp qp).le]
  norm_num;ring
theorem drude_weight_match {Q:Charge}{G h:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)(i j:Fin 3):
    drude Q G i j=boundaryDensity Q 1 G h i*boundaryDensity Q 1 G h j/(4*common 1 G*stateEnergy Q 1 h/3):=by
  rw [boundary_charge gp hp qp,boundary_charge gp hp qp]
  unfold drude common stateEnergy
  have M:=horizonM_pos hp qp
  norm_num
  field_simp [M.ne',gp.ne',pi_ne_zero]
  rw [sq_sqrt M.le]
  <;>ring
theorem actual_static_physical_current {Q:Charge}{G h r:ℝ}(gp:0<G)(hp:0<h)(rp:0<r)(qp:∀i,0≤Q i)(a:Vec)(i:Fin 3):
    (kinetic Q (horizonM Q h) r i*deriv (fun z=>modeA Q a z i) r+
      density Q (horizonM Q h) r i*modeV Q (horizonM Q h) a r)/(16*π*G)=
      ∑j:Fin 3,drude Q G i j*a j:=by
  have M:=horizonM_pos hp qp
  rw [original_radial_momentum M rp qp,actual_constant_momentum M rp qp]
  unfold overlap drude
  norm_num [Fin.sum_univ_three]
  ring
theorem drude_nonnegative {Q:Charge}{G:ℝ}(gp:0<G)(a:Vec):
    0≤∑i:Fin 3,∑j:Fin 3,a i*drude Q G i j*a j:=by
  have E:(∑i:Fin 3,∑j:Fin 3,a i*drude Q G i j*a j)=(overlap Q a)^2/(16*π*G):=by
    unfold drude overlap
    norm_num [Fin.sum_univ_three]
    ring
  rw [E]
  positivity
#print axioms drude_weight_match
#print axioms actual_static_physical_current
#print axioms drude_nonnegative
end AdS5CFT4.Gauge.STUIncoherent
