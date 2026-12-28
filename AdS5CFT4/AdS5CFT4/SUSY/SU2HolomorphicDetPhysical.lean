import AdS5CFT4.SUSY.SU2HolomorphicPauliProject
import AdS5CFT4.SUSY.SU2HolomorphicDetTower

/-! Independent genuinely nonprotected all-power
three-flavor physical tower at finite SU(2). Its generator
is the original gauge-invariant cubic trace (trace of one
scalar times the other commutator), and its physical state
is the true center-projected embedding, not a formal
flavor determinant only. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial Finset Matrix
open scoped BigOperators

def cubicTrace :Ambient (Fin 3):=
  (HolomorphicFterm.letter (ι:=Fin 2) (0:Fin 3)*
    (HolomorphicFterm.letter (1:Fin 3)*HolomorphicFterm.letter (2:Fin 3)-
      HolomorphicFterm.letter (2:Fin 3)*HolomorphicFterm.letter (1:Fin 3))).trace

theorem actual_cubic_trace_read:
    pauliRead cubicTrace=C (4*Complex.I)*determinantState:=by
  unfold cubicTrace Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.sub_apply,HolomorphicFterm.letter,map_sum,map_mul,map_sub,read_X]
  norm_num [pauli,Fin.sum_univ_two,Fin.sum_univ_three,determinantState,map_mul,map_neg,map_ofNat]
  ring

theorem actual_cubic_trace_projection:
    HolomorphicTraceless.P cubicTrace=C (4*Complex.I)*pauliEmbed determinantState:=by
  rw [←actual_embed_read_projection,actual_cubic_trace_read,map_mul]
  simp [pauliEmbed,substitute]

theorem actual_det_tower_physical(m:ℕ):
    HolomorphicFterm.H (pauliEmbed (determinantState^m))=
      C (6*(m:ℂ)*((m:ℂ)+1))*pauliEmbed (determinantState^m):=by
  rw [physical_SU2_H_on_actual_state,←actual_flavor_casimir,actual_det_tower_H]
  simp only [map_mul,map_add,map_one,map_natCast,map_ofNat]

theorem actual_det_tower_measured_nonzero(m:ℕ):pauliEmbed (determinantState^m)≠0:=by
  intro H
  have E:=congrArg pauliRead H
  rw [pauli_read_embed,map_zero] at E
  exact actual_det_tower_nonzero m E

#print axioms actual_cubic_trace_projection
#print axioms actual_det_tower_physical
#print axioms actual_det_tower_measured_nonzero
end AdS5CFT4.SUSY.SU2Holomorphic
