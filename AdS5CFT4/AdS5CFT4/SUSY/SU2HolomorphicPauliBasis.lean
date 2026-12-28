import AdS5CFT4.Perturbative.HolomorphicFtermVertex

/-! Actual SU(2) color basis for an arbitrary number of
holomorphic scalar flavors. Use literal Pauli matrices and
their trace-duals σ/2; the nonunit choice of coordinates
does not change a number-preserving Hamiltonian. Exact
finite matrix trace and commutator contractions supply the
color factor two rather than postulating ε contractions. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Matrix Finset
open scoped BigOperators

abbrev Mat2:=Matrix (Fin 2) (Fin 2) ℂ

def pauli (r:Fin 3):Mat2:=
  if r=0 then !![0,1;1,0] else if r=1 then !![0,-Complex.I;Complex.I,0] else !![1,0;0,-1]

def dualPauli (r:Fin 3):Mat2:=(1/2:ℂ) • pauli r

lemma pauli_trace(r:Fin 3):(pauli r).trace=0:=by
  fin_cases r <;> norm_num [pauli,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
lemma dual_trace(r:Fin 3):(dualPauli r).trace=0:=by
  rw [dualPauli,Matrix.trace_smul,pauli_trace,smul_zero]

theorem trace_dual(r s:Fin 3):(dualPauli r*pauli s).trace=if r=s then 1 else 0:=by
  fin_cases r <;>fin_cases s <;>
    norm_num [dualPauli,pauli,Matrix.trace,Matrix.diag,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,Complex.I_mul_I] <;> ring_nf <;>norm_num [Complex.I_sq]

theorem true_pauli_completeness(i j k l:Fin 2):
    ∑r:Fin 3,pauli r i j * dualPauli r l k=
      (if i=k∧j=l then 1 else 0)-(if i=j∧k=l then (1/2:ℂ) else 0):=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>fin_cases l <;>
    norm_num [pauli,dualPauli,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three,Complex.I_mul_I] <;>ring_nf <;>norm_num [Complex.I_sq]

def bracket (A B:Mat2):Mat2:=A*B-B*A

#print axioms trace_dual
#print axioms true_pauli_completeness
end AdS5CFT4.SUSY.SU2Holomorphic
