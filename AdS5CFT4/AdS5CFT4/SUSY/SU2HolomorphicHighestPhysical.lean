import AdS5CFT4.SUSY.SU2HolomorphicHighestWeight
import AdS5CFT4.SUSY.SU2HolomorphicPauliProject

/-! Physical energy of ANY actual three-flavor highest
weight polynomial. Actual existence and gauge-invariance
of a given weight vector are separate; no representation
classification is postulated. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial

theorem actual_highest_physical(wt:Fin 3→ℂ)(p:V (Fin 3))(H:highestWeight wt p):
    HolomorphicFterm.H (pauliEmbed p)=C (highestEnergy wt)*pauliEmbed p:=by
  rw [physical_SU2_H_on_actual_state,←actual_flavor_casimir,actual_highest_energy wt p H,map_mul,embed_C]

theorem actual_highest_nonzero(p:V (Fin 3))(A:p≠0):pauliEmbed p≠0:=by
  intro H
  have Z:=congrArg pauliRead H
  rw [pauli_read_embed,map_zero] at Z
  exact A Z

#print axioms actual_highest_physical
end AdS5CFT4.SUSY.SU2Holomorphic
