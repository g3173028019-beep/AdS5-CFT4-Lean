import AdS5CFT4.SUSY.SU2HolomorphicPauliChart

/-! Read the original matrix commutator source and the
original normal-ordered matrix derivative commutator
separately in the Pauli chart. The relative minus and
transpose belong to the actual two derivative legs. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial Finset Matrix
open scoped BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]

def creationColor(a b:F)(i j:Fin 2):V F:=
  ∑r:Fin 3,∑s:Fin 3,X (a,r)*X (b,s)*C (bracket (pauli r) (pauli s) i j)

def derivativeColor(a b:F)(i j:Fin 2)(p:V F):V F:=
  ∑r:Fin 3,∑s:Fin 3,C (-bracket (dualPauli r) (dualPauli s) j i)*
    pderiv (b,s) (pderiv (a,r) p)

theorem read_original_gen (a b:F)(H:a<b)(i j:Fin 2):
    pauliRead (HolomorphicFterm.gen (⟨(a,b),H⟩,i,j))=creationColor a b i j:=by
  fin_cases i <;>fin_cases j <;>
    norm_num [HolomorphicFterm.gen,creationColor,bracket,pauli,Matrix.mul_apply,
      Matrix.sub_apply,Fin.sum_univ_two,Fin.sum_univ_three,pauliRead,pauliEntry] <;>ring

theorem read_original_low (a b:F)(H:a<b)(i j:Fin 2)(p:V F):
    pauliRead (HolomorphicFterm.low (⟨(a,b),H⟩,i,j) (pauliEmbed p))=derivativeColor a b i j p:=by
  unfold HolomorphicFterm.low
  simp only [map_sum,map_sub]
  have S(k:Fin 2):
      pauliRead (pderiv (a,k,j) (pderiv (b,i,k) (pauliEmbed p)))=
        ∑r:Fin 3,∑s:Fin 3,C (dualPauli r j k*dualPauli s k i)*
          pderiv (b,s) (pderiv (a,r) p):=by
    rw [pderiv_comm (a,k,j) (b,i,k),read_second_pauli]
  simp_rw [S]
  simp_rw [read_second_pauli]
  have Csq:(C (1/2:ℂ):V F)^2=C (1/4:ℂ):=by rw [←map_pow];norm_num
  fin_cases i <;>fin_cases j <;>
    norm_num [derivativeColor,bracket,dualPauli,pauli,Matrix.mul_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Fin.sum_univ_two,Fin.sum_univ_three,Complex.I_mul_I] <;>ring_nf <;>rw [Csq] <;>ring

#print axioms read_original_gen
#print axioms read_original_low
end AdS5CFT4.SUSY.SU2Holomorphic
