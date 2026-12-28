import AdS5CFT4.SUSY.BMNMatrixDifferential
import AdS5CFT4.SUSY.BMNGenericLeibniz
/-! Every center trace variable is closed under the true
arbitrary-rank classical matrix supercharge. The variations of
all traceless constraints vanish by the exact matrix commutator
trace identities, not by discarding center degrees by fiat. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset
open scoped Classical BigOperators

def scalarTrace (N:ℕ) (m:Fl):A N:=∑i:Fin N,Finsupp.single 0
    (algebraMap (R N) (E N) (MvPolynomial.X (m,i,i)))
def fermionTrace (N:ℕ) (m:Fl):A N:=∑i:Fin N,Finsupp.single 0 (ψ N (m,i,i))
def fieldTrace (N:ℕ):A N:=∑i:Fin N,Finsupp.single (Finsupp.single (i,i) 1) 1

theorem Q_scalarTrace (N:ℕ) (m:Fl):Q N (scalarTrace N m)=0:=by
  simp [scalarTrace,map_sum,Q_φ_read]
theorem Q_fermionTrace (N:ℕ) (m:Fl):Q N (fermionTrace N m)=0:=by
  rw [fermionTrace,map_sum]
  simp only [Q_ψ_read]
  change (∑i:Fin N,(Finsupp.lsingle (R:=R N) (M:=E N) 0) (algebraMap (R N) (E N) (qPsi N (m,i,i))))=0
  rw [←map_sum,←map_sum]
  change Finsupp.single 0 (algebraMap (R N) (E N) (Matrix.trace (qMat N m)))=0
  rw [qPsi_traceless,map_zero,Finsupp.single_zero]
theorem Q_fieldTrace (N:ℕ):Q N (fieldTrace N)=0:=by
  rw [fieldTrace,map_sum]
  simp only [Q_f_read]
  change (∑i:Fin N,(Finsupp.lsingle (R:=R N) (M:=E N) 0) (∑j:Label N,fCoeff N (i,i) j • ψ N j))=0
  rw [←map_sum,sum_comm]
  simp only [←sum_smul,fCoeff_traceless,zero_smul,sum_const_zero,map_zero]

def centerVar (N:ℕ):((Fl⊕Fl)⊕Unit)→A N
  | .inl (.inl m)=>scalarTrace N m
  | .inl (.inr m)=>fermionTrace N m
  | .inr _=>fieldTrace N

theorem all_center_closed (N:ℕ) (c:(Fl⊕Fl)⊕Unit):Q N (centerVar N c)=0 := by
  rcases c with (m|m)|u
  · exact Q_scalarTrace N m
  · exact Q_fermionTrace N m
  · exact Q_fieldTrace N

theorem all_center_parity (N:ℕ) (c:(Fl⊕Fl)⊕Unit):
    BMNGeneric.parity (centerVar N c)=
      (match c with | .inl (.inr _) => (-1:R N) | _ => 1) • centerVar N c := by
  rcases c with (m|m)|u
  · simp [centerVar,scalarTrace,BMNGeneric.parity_read,BMNGeneric.parityE.commutes]
  · simp only [centerVar,fermionTrace,map_sum,BMNGeneric.parity_read,ψ,BMNGeneric.parity_ι,
      ←Finsupp.single_neg,←sum_neg_distrib,neg_one_smul]
  · simp [centerVar,fieldTrace,BMNGeneric.parity_read]

#print axioms all_center_closed
#print axioms all_center_parity
end AdS5CFT4.SUSY.BMNMatrix
