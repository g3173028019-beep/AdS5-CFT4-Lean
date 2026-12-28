import AdS5CFT4.SUSY.SU2HolomorphicGramPhysical

/-! Finite-color trace words of three traceless 2×2
holomorphic matrices obey the genuine scalar-valued
Clifford anticommutator in the physical polynomial
matrix ring. The scalar entries here are the same actual
Gram coordinates whose highest principal minors diagonalize H. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative
open MvPolynomial Matrix Finset
open scoped BigOperators Matrix

abbrev ColorMat:=Matrix (Fin 2) (Fin 2) Three

def actualLetter(i:Fin 3):ColorMat:=fun a b=>pauliEntry (i,a,b)

lemma actual_letter_read(i:Fin 3):
    (HolomorphicFterm.letter (F:=Fin 3) (ι:=Fin 2) i).map pauliRead=actualLetter i:=by
  ext a b
  simp [actualLetter,HolomorphicFterm.letter,pauliEntry]

theorem actual_anticommutator(i j:Fin 3):
    actualLetter i*actualLetter j+actualLetter j*actualLetter i=
      (2*gramEntry i j) • (1:ColorMat):=by
  apply Matrix.ext
  intro a b
  fin_cases a <;>fin_cases b <;>
    simp [actualLetter,pauliEntry,pauli,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,gramEntry,Fin.sum_univ_two,Fin.sum_univ_three,smul_eq_mul] <;>
    ring_nf <;> try rw [←map_pow,Complex.I_sq,map_neg,map_one] <;>ring

lemma actual_square(i:Fin 3):
    actualLetter i*actualLetter i=gramEntry i i • (1:ColorMat):=by
  have H:=actual_anticommutator i i
  apply Matrix.ext
  intro a b
  have E:=congrArg (fun M:ColorMat=>M a b) H
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at E ⊢
  apply mul_left_cancel₀ (a:=(2:Three)) (by norm_num)
  simpa [two_mul,add_mul,mul_assoc] using E

lemma actual_swap(i j:Fin 3):
    actualLetter j*actualLetter i=(2*gramEntry i j) • (1:ColorMat)-actualLetter i*actualLetter j:=by
  have H:=actual_anticommutator i j
  rw [←H]
  abel

lemma actual_trace_single(i:Fin 3):(actualLetter i).trace=0:=by
  simp [actualLetter,pauliEntry,pauli,Matrix.trace,Matrix.diag,Fin.sum_univ_two,Fin.sum_univ_three]

lemma actual_trace_pair(i j:Fin 3):(actualLetter i*actualLetter j).trace=2*gramEntry i j:=by
  have H:=congrArg Matrix.trace (actual_anticommutator i j)
  rw [Matrix.trace_add,Matrix.trace_mul_comm (actualLetter j) (actualLetter i),
    Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at H
  norm_num at H
  apply mul_left_cancel₀ (a:=(2:Three)) (by norm_num)
  simpa [two_mul,mul_two,add_mul,mul_assoc] using H

lemma actual_trace_triple:
    (actualLetter 0*actualLetter 1*actualLetter 2).trace=C (2*Complex.I)*determinantState:=by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,actualLetter]
  norm_num [pauliEntry,pauli,Fin.sum_univ_two,Fin.sum_univ_three,determinantState,map_mul,map_neg,map_ofNat]
  ring_nf
  try rw [←map_pow,Complex.I_sq,map_neg,map_one]
  try ring

#print axioms actual_anticommutator
#print axioms actual_square
#print axioms actual_trace_triple
end AdS5CFT4.SUSY.SU2Holomorphic
