import AdS5CFT4.Moduli.SU2MonopolePhaseTheta
/-! True finite reduced phase kinetic integral and θ total
derivative produce the Witten shift in the canonical momentum.
The phase circle quantization uses periodic wavefunctions of
the selected adjoint collective coordinate as physical input. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole.Phase
open Real Filter Set
open scoped Topology

def phaseL(v g2 theta speed:ℝ):ℝ:= kinetic v g2 speed+topologicalLagrangian v theta speed
def phaseMomentum(v g2 theta speed:ℝ):ℝ:=deriv (phaseL v g2 theta) speed

theorem inertia_pos {v g2:ℝ}(vp:0<v)(gp:0<g2):0 < inertia v g2:=by
  unfold inertia
  positivity

theorem actual_phase_momentum {v:ℝ}(vp:0<v)(g2 theta speed:ℝ):
    HasDerivAt (phaseL v g2 theta) (inertia v g2*speed-theta/(2*π)) speed:=by
  rw [show phaseL v g2 theta=(fun s:ℝ=>inertia v g2*s^2/2-theta/(2*π)*s) by
    funext s
    unfold phaseL
    rw [actual_phase_inertia vp,actual_theta_term vp];ring]
  apply ((((hasDerivAt_id speed).pow 2).const_mul (inertia v g2)).div_const 2).sub
    ((hasDerivAt_id speed).const_mul (theta/(2*π))) |>.congr_deriv
  simp only [id_eq,mul_one]
  ring

def angularSpeed(v g2 theta P:ℝ):ℝ:=(P+theta/(2*π))/inertia v g2

theorem exact_charge_momentum {v g2:ℝ}(vp:0<v)(gp:0<g2)(theta P:ℝ):
    phaseMomentum v g2 theta (angularSpeed v g2 theta P)=P:=by
  unfold phaseMomentum
  rw [(actual_phase_momentum vp g2 theta _).deriv]
  unfold angularSpeed
  field_simp [(inertia_pos vp gp).ne']
  <;>ring

theorem actual_Witten_flux {v g2:ℝ}(vp:0<v)(gp:0<g2)(theta P:ℝ):
    Tendsto (phaseFlux v g2 (angularSpeed v g2 theta P)) atTop (𝓝 (P+theta/(2*π))):=by
  have H:inertia v g2*angularSpeed v g2 theta P=P+theta/(2*π):=by
    unfold angularSpeed
    field_simp [(inertia_pos vp gp).ne']
  rw [←H]
  exact actual_phase_flux_infty vp _ _

def phaseHamiltonian(v g2 theta P:ℝ):ℝ:=
    P*angularSpeed v g2 theta P-phaseL v g2 theta (angularSpeed v g2 theta P)

theorem exact_phase_Hamiltonian {v g2:ℝ}(vp:0<v)(gp:0<g2)(theta P:ℝ):
    phaseHamiltonian v g2 theta P=(P+theta/(2*π))^2/(2*inertia v g2):=by
  unfold phaseHamiltonian phaseL
  rw [actual_phase_inertia vp,actual_theta_term vp]
  unfold angularSpeed
  field_simp [(inertia_pos vp gp).ne',Real.pi_ne_zero]
  <;>ring

theorem phase_period_shift {v g2:ℝ}(vp:0<v)(gp:0<g2)(theta P:ℝ):
    phaseHamiltonian v g2 (theta+2*π) (P-1)=phaseHamiltonian v g2 theta P:=by
  rw [exact_phase_Hamiltonian vp gp,exact_phase_Hamiltonian vp gp]
  congr 1
  field_simp [Real.pi_ne_zero]
  <;>ring

#print axioms actual_phase_momentum
#print axioms actual_Witten_flux
#print axioms exact_phase_Hamiltonian
#print axioms phase_period_shift
end AdS5CFT4.Moduli.SU2Monopole.Phase
