import AdS5CFT4.SUSY.SU2HolomorphicLinearChain
import AdS5CFT4.SUSY.SU2HolomorphicFlavorAlgebra

/-! Actual rectangular Pauli chart for each finite set of
holomorphic flavors. The embedding uses the trace-dual
coordinates on the original independent matrix entries;
the read map substitutes the real physical traceless
matrix form. Their composition is the identity on Pauli
polynomials, so no spurious eigenstate is introduced. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial Finset Matrix
open scoped BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]
abbrev Ambient(F:Type*):=HolomorphicFterm.Poly F (Fin 2)

def dualCoefficient (i:F×Fin 3)(j:F×Fin 2×Fin 2):ℂ:=
  if i.1=j.1 then dualPauli i.2 j.2.2 j.2.1 else 0
def pauliEmbed:V F→ₐ[ℂ]Ambient F:=substitute dualCoefficient

def pauliEntry (i:F×Fin 2×Fin 2):V F:=∑r:Fin 3,C (pauli r i.2.1 i.2.2)*X (i.1,r)
def pauliRead:Ambient F→ₐ[ℂ]V F:=aeval pauliEntry

@[simp] lemma read_X(a:F)(i j:Fin 2):
    pauliRead (X (a,i,j))=∑r:Fin 3,C (pauli r i j)*X (a,r):=by
  simp [pauliRead,pauliEntry]

@[simp] lemma read_C(z:ℂ):pauliRead (F:=F) (C z)=C z:=by simp [pauliRead]
@[simp] lemma embed_C(z:ℂ):pauliEmbed (F:=F) (C z)=C z:=by simp [pauliEmbed,substitute]

lemma dual_expansion(a:F)(r:Fin 3):
    (∑i:Fin 2,∑j:Fin 2,C (dualPauli r j i)*pauliEntry (a,i,j))=X (a,r):=by
  unfold pauliEntry
  simp_rw [Finset.mul_sum,←mul_assoc,←map_mul]
  have J(i:Fin 2):
      (∑j:Fin 2,∑s:Fin 3,C (dualPauli r j i*pauli s i j)*X (a,s))=
       ∑s:Fin 3,∑j:Fin 2,C (dualPauli r j i*pauli s i j)*X (a,s):=Finset.sum_comm
  simp_rw [J]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,←map_sum]
  have T(s:Fin 3):(∑i:Fin 2,∑j:Fin 2,dualPauli r j i*pauli s i j)=
      (dualPauli r*pauli s).trace:=by rw [Finset.sum_comm];rfl
  simp_rw [T,trace_dual]
  simp [apply_ite C,ite_mul]

lemma pauli_read_embed_X(a:F)(r:Fin 3):
    pauliRead (pauliEmbed (X (a,r)))=X (a,r):=by
  change pauliRead (substitute dualCoefficient (X (a,r)))=_
  simp only [substitute,aeval_X,linearImage,map_sum,map_mul,read_C,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simpa [dualCoefficient,pauliRead,pauliEntry] using dual_expansion a r
  · intro b _ H
    simp [dualCoefficient,H,Ne.symm H]
  · simp

theorem pauli_read_embed(p:V F):pauliRead (pauliEmbed p)=p:=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [pauliRead,pauliEmbed,substitute]
  | add p q hp hq=>simp [hp,hq]
  | mul_X p i hp=>
    rcases i with ⟨a,r⟩
    rw [map_mul,map_mul,hp,pauli_read_embed_X]

theorem read_second_pauli (a b:F)(i j k l:Fin 2)(p:V F):
    pauliRead (pderiv (b,k,l) (pderiv (a,i,j) (pauliEmbed p)))=
      ∑r:Fin 3,∑s:Fin 3,C (dualPauli r j i*dualPauli s l k)*pderiv (b,s) (pderiv (a,r) p):=by
  change pauliRead (pderiv (b,k,l) (pderiv (a,i,j) (substitute dualCoefficient p)))=_
  rw [rectangular_second_chain,←show pauliEmbed _=substitute dualCoefficient _ from rfl,
    pauli_read_embed]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · apply sum_congr rfl
    intro r _
    rw [Finset.sum_eq_single b]
    · simp [dualCoefficient]
    · intro d _ H;simp [dualCoefficient,H,Ne.symm H]
    · simp
  · intro c _ H;simp [dualCoefficient,H,Ne.symm H]
  · simp

#print axioms pauli_read_embed
#print axioms read_second_pauli
end AdS5CFT4.SUSY.SU2Holomorphic
