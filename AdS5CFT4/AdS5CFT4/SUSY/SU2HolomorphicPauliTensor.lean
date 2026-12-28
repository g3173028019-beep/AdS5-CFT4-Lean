import AdS5CFT4.SUSY.SU2HolomorphicPauliBracket

noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Matrix Finset
open scoped BigOperators
theorem physical_commutator_tensor(r s u v:Fin 3):
    -(bracket (pauli r) (pauli s)*bracket (dualPauli u) (dualPauli v)).trace=
      2*((if r=u∧s=v then (1:ℂ) else 0)-(if r=v∧s=u then 1 else 0)):=by
  rw [actual_pauli_bracket,dual_bracket]
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,smul_smul,Matrix.trace_mul_comm (pauli _) (dualPauli _),trace_dual]
  rw [←Finset.sum_neg_distrib]
  have E(t:Fin 3):
      -(∑j:Fin 3,(Complex.I*eps3 u v t)*(2*Complex.I*eps3 r s j)*
        (if t=j then 1 else 0))=2*(eps3 r s t*eps3 u v t):=by
    simp [mul_ite]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [E,←Finset.mul_sum,eps_contract]

#print axioms physical_commutator_tensor
end AdS5CFT4.SUSY.SU2Holomorphic
