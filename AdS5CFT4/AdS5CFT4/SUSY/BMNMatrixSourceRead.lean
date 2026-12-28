import AdS5CFT4.SUSY.BMNMatrixDifferential
/-! The f-source coefficients in the actual polynomial
differential read back into the literal exterior-valued
matrix commutator. Conjugating by a common constant
inverse pair transforms that source covariantly, without
assuming scalar coefficients commute with the odd operators. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset Matrix
open scoped Classical BigOperators

abbrev EMat (N:ℕ):=Matrix (Fin N) (Fin N) (E N)
def φE (N:ℕ) (m:Fl):EMat N:=fun i j=>algebraMap (R N) (E N) (φ N m i j)
def ψE (N:ℕ) (m:Fl):EMat N:=fun i j=>ψ N (m,i,j)
def qFMat (N:ℕ):EMat N:=∑m:Fl,br (φE N m) (ψE N m)

lemma fCoeff_entry {N:ℕ} (m:Fl) (i j a b:Fin N):
    fCoeff N (i,j) (m,a,b)=
      (if b=j then φ N m i a else 0)-(if a=i then φ N m b j else 0) := by
  unfold fCoeff br entry unit
  simp [Matrix.mul_apply,Matrix.single,ite_and,mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq']

theorem actual_matrix_Qf (N:ℕ) (i j:Fin N):
    (∑k:Label N,fCoeff N (i,j) k • ψ N k)=qFMat N i j := by
  rw [Fintype.sum_prod_type]
  unfold qFMat
  rw [Matrix.sum_apply]
  apply sum_congr rfl
  intro m _
  rw [Fintype.sum_prod_type]
  simp only [fCoeff_entry,sub_smul,sum_sub_distrib,ite_smul,zero_smul]
  have LE:(∑a:Fin N,∑b:Fin N,if b=j then φ N m i a • ψ N (m,a,b) else 0)=
      ∑a:Fin N,φ N m i a • ψ N (m,a,j) := by simp
  have F:(∑a:Fin N,∑b:Fin N,if a=i then φ N m b j • ψ N (m,a,b) else 0)=
      ∑b:Fin N,φ N m b j • ψ N (m,i,b):=by rw [sum_comm];simp
  rw [LE,F]
  unfold br φE ψE
  simp only [Matrix.sub_apply,Algebra.smul_def]
  change (∑k:Fin N,algebraMap (R N) (E N) (φ N m i k)*ψ N (m,k,j))-
      (∑k:Fin N,algebraMap (R N) (E N) (φ N m k j)*ψ N (m,i,k))=
    (∑k:Fin N,algebraMap (R N) (E N) (φ N m i k)*ψ N (m,k,j))-
      (∑k:Fin N,ψ N (m,i,k)*algebraMap (R N) (E N) (φ N m k j))
  rw [show (∑b:Fin N,algebraMap (R N) (E N) (φ N m b j)*ψ N (m,i,b))=
      ∑b:Fin N,ψ N (m,i,b)*algebraMap (R N) (E N) (φ N m b j) from by
        apply sum_congr rfl
        intro b _
        exact Algebra.commutes _ _]

theorem Q_f_matrix_read (N:ℕ) (i j:Fin N):
    Q N (Finsupp.single (Finsupp.single (i,j) 1) 1)=Finsupp.single 0 (qFMat N i j) := by
  rw [Q_f_read,actual_matrix_Qf]

lemma br_conjugation {A:Type*}[Ring A] (g h X Y:A) (H:h*g=1):
    br (g*X*h) (g*Y*h)=g*br X Y*h := by
  have E (U V:A):(g*U*h)*(g*V*h)=g*(U*V)*h:=by
    calc
      _=g*U*(h*g)*V*h := by noncomm_ring
      _=_ := by rw [H,mul_one,mul_assoc g U V]
  unfold br
  rw [E,E]
  noncomm_ring

theorem conjugate_Qf {N:ℕ} (g h:EMat N) (H:h*g=1):
    (∑m:Fl,br (g*φE N m*h) (g*ψE N m*h))=g*qFMat N*h := by
  simp_rw [br_conjugation _ _ _ _ H]
  rw [qFMat,Matrix.mul_sum,Matrix.sum_mul]

theorem conjugate_Qpsi {N:ℕ} (g h:Mat N) (H:h*g=1) (m:Fl):
    br (g*φ N (m+1)*h) (g*φ N (m+2)*h)=g*qMat N m*h :=
  br_conjugation _ _ _ _ H

#print axioms actual_matrix_Qf
#print axioms Q_f_matrix_read
#print axioms conjugate_Qf
#print axioms conjugate_Qpsi
end AdS5CFT4.SUSY.BMNMatrix
