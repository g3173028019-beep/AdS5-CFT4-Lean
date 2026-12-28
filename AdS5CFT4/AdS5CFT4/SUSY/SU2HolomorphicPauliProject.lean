import AdS5CFT4.SUSY.SU2HolomorphicCasimirPhysical
import AdS5CFT4.Perturbative.HolomorphicTracelessHamiltonian

/-! The Pauli chart is exactly the measured SU(2) trace-free
polynomial subspace: embedding after reading is the true
Gaussian center projector. Thus the color Casimir equation
holds in the actual physical Fock polynomial space, not
merely on a family of selected matrices. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial Finset Matrix
open scoped BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]

lemma pauli_embed_X (a:F)(r:Fin 3):
    pauliEmbed (X (a,r))=∑i:Fin 2,∑j:Fin 2,C (dualPauli r j i)*X (a,i,j):=by
  simp only [pauliEmbed,substitute,aeval_X,linearImage,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp [dualCoefficient]
  · intro b _ H;simp [dualCoefficient,Ne.symm H]
  · simp

lemma embed_read_X (a:F)(i j:Fin 2):
    pauliEmbed (pauliRead (X (a,i,j)))=HolomorphicTraceless.P (X (a,i,j)):=by
  rw [read_X,map_sum,HolomorphicTraceless.proj_X]
  simp_rw [map_mul,pauli_embed_X,embed_C,Finset.mul_sum,←mul_assoc,←map_mul]
  rw [Finset.sum_comm]
  have S(k:Fin 2):
      (∑r:Fin 3,∑l:Fin 2,C (pauli r i j*dualPauli r l k)*X (a,k,l))=
        ∑l:Fin 2,C ((if i=k∧j=l then 1 else 0)-(if i=j∧k=l then (1/2:ℂ) else 0))*X (a,k,l):=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,←map_sum,true_pauli_completeness]
  simp_rw [S]
  by_cases H:i=j
  · subst j
    simp [HolomorphicTraceless.c,HolomorphicTraceless.tr,map_sub,sub_mul,Finset.sum_sub_distrib,
      apply_ite C,map_zero,map_one,ite_mul]
    fin_cases i <;>simp <;>ring
  · simp [H,HolomorphicTraceless.c,map_sub,sub_mul,Finset.sum_sub_distrib,
      apply_ite C,map_zero,map_one,ite_mul]
    fin_cases i <;>fin_cases j <;>simp_all

theorem actual_embed_read_projection(p:Ambient F):
    pauliEmbed (pauliRead p)=HolomorphicTraceless.P p:=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [pauliRead,pauliEmbed,substitute]
  | add p q hp hq=>simp [hp,hq]
  | mul_X p i hp=>
    rcases i with ⟨a,i,j⟩
    simp only [map_mul,hp,embed_read_X]

theorem actual_pauli_embedded_fixed(p:V F):
    HolomorphicTraceless.P (pauliEmbed p)=pauliEmbed p:=by
  rw [←actual_embed_read_projection,pauli_read_embed]

theorem physical_SU2_H_on_actual_state (p:V F):
    HolomorphicFterm.H (pauliEmbed p)=pauliEmbed
      (occupation (occupation p)+((Fintype.card F:V F)-1)*occupation p-flavorCasimir p):=by
  rw [←physical_SU2_H_casimir,actual_embed_read_projection,←HolomorphicTraceless.H_projection,
    actual_pauli_embedded_fixed]

#print axioms actual_embed_read_projection
#print axioms physical_SU2_H_on_actual_state
end AdS5CFT4.SUSY.SU2Holomorphic
