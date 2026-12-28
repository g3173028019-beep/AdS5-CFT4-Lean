import AdS5CFT4.SUSY.SU2HolomorphicPauliVertex
import AdS5CFT4.SUSY.SU2HolomorphicPauliTensor

/-! Exact finite color contraction of the actual two
creation and two derivative legs in the Pauli chart.
Swap the true finite sums before taking the independently
computed trace tensor, so no large color enumeration or
truncation of the polynomial is needed. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial Finset Matrix
open scoped BigOperators

lemma finite_pair_contract {I J:Type*}[Fintype I][Fintype J]{F:Type*}
    (x y:J→V F)(A B:J→I→ℂ):
    (∑i:I,(∑r:J,x r*C (A r i))*(∑s:J,C (B s i)*y s))=
      ∑r:J,∑s:J,x r*C (∑i:I,A r i*B s i)*y s:=by
  calc
    _=∑i:I,∑r:J,∑s:J,x r*C (A r i*B s i)*y s:=by
      apply sum_congr rfl
      intro i _
      simp only [Finset.sum_mul,Finset.mul_sum,map_mul]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      ring
    _=∑r:J,∑s:J,∑i:I,x r*C (A r i*B s i)*y s:=by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    _=_:=by simp only [map_sum,Finset.mul_sum,Finset.sum_mul]

abbrev ColorPair:=Fin 3×Fin 3
abbrev MatrixPair:=Fin 2×Fin 2

def creatorTensor(r:ColorPair)(i:MatrixPair):ℂ:=bracket (pauli r.1) (pauli r.2) i.1 i.2
def removerTensor(s:ColorPair)(i:MatrixPair):ℂ:= -bracket (dualPauli s.1) (dualPauli s.2) i.2 i.1

theorem actual_color_contract (r s:ColorPair):
    (∑i:MatrixPair,creatorTensor r i*removerTensor s i)=
      2*((if r=s then (1:ℂ) else 0)-(if r=s.swap then 1 else 0)):=by
  rw [Fintype.sum_prod_type]
  have E:(∑i:Fin 2,∑j:Fin 2,creatorTensor r (i,j)*removerTensor s (i,j))=
      -(bracket (pauli r.1) (pauli r.2)*bracket (dualPauli s.1) (dualPauli s.2)).trace:=by
    simp [creatorTensor,removerTensor,Matrix.trace,Matrix.diag,Matrix.mul_apply,
      ←Finset.sum_neg_distrib] <;>ring
  rw [E,physical_commutator_tensor]
  simp [Prod.ext_iff]

variable {F:Type*}[Fintype F][LinearOrder F]

lemma tensor_pair_sum (x y:ColorPair→V F)(r:ColorPair):
    (∑s:ColorPair,x r*C (2*((if r=s then (1:ℂ) else 0)-(if r=s.swap then 1 else 0)))*y s)=
      2*x r*(y r-y r.swap):=by
  have E(s:ColorPair):r=s.swap↔r.swap=s:=by
    constructor
    · intro h;rw [h,Prod.swap_swap]
    · intro h;rw [←h,Prod.swap_swap]
  simp only [map_mul,map_sub,apply_ite C,map_one,map_zero,sub_mul,mul_sub,Finset.sum_sub_distrib,E]
  simp [mul_ite,ite_mul,map_ofNat]
  ring

#print axioms finite_pair_contract
#print axioms actual_color_contract
#print axioms tensor_pair_sum
end AdS5CFT4.SUSY.SU2Holomorphic
