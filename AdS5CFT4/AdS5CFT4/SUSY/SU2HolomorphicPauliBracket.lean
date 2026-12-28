import AdS5CFT4.SUSY.SU2HolomorphicPauliBasis

/-! Compute the finite Pauli commutator table ONCE in the
actual matrices, then use the separate trace-dual identity.
The color contraction no longer requires a large expansion
of 81 products of four matrices. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Matrix Finset
open scoped BigOperators

def eps3(r s u:Fin 3):ℂ:=
  if (r=0∧s=1∧u=2)∨(r=1∧s=2∧u=0)∨(r=2∧s=0∧u=1) then 1
  else if (r=1∧s=0∧u=2)∨(r=2∧s=1∧u=0)∨(r=0∧s=2∧u=1) then -1 else 0

theorem actual_pauli_bracket(r s:Fin 3):
    bracket (pauli r) (pauli s)=∑u:Fin 3,(2*Complex.I*eps3 r s u) • pauli u:=by
  ext i j
  fin_cases r <;>fin_cases s <;>fin_cases i <;>fin_cases j <;>
    norm_num [bracket,pauli,eps3,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
      Fin.sum_univ_two,Fin.sum_univ_three,Complex.I_mul_I,smul_eq_mul] <;>ring_nf <;>norm_num [Complex.I_sq]

lemma dual_bracket(u v:Fin 3):
    bracket (dualPauli u) (dualPauli v)=∑h:Fin 3,(Complex.I*eps3 u v h) • dualPauli h:=by
  unfold bracket dualPauli
  have H:=actual_pauli_bracket u v
  unfold bracket at H
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←smul_sub,show (1/2:ℂ)*(1/2)=1/4 by norm_num]
  rw [H,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  simp only [smul_smul]
  congr 1
  ring

lemma eps_contract(r s u v:Fin 3):
    ∑t:Fin 3,eps3 r s t*eps3 u v t=
      (if r=u∧s=v then (1:ℂ) else 0)-(if r=v∧s=u then 1 else 0):=by
  fin_cases r <;>fin_cases s <;>fin_cases u <;>fin_cases v <;>
    norm_num [eps3,Fin.sum_univ_three]

#print axioms actual_pauli_bracket
#print axioms dual_bracket
#print axioms eps_contract
end AdS5CFT4.SUSY.SU2Holomorphic
