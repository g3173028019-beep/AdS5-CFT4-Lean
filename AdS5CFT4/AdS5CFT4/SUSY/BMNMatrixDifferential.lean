import AdS5CFT4.SUSY.BMNMatrixQSource
import AdS5CFT4.SUSY.BMNGenericDifferential
/-! Bind the actual arbitrary finite-rank matrix source to the
rank-independent exterior/Finsupp polynomial differential.
Both Q²=0 and every letter value are properties of its original
linear operator, not a symbol-only Lie identity. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset
open scoped Classical BigOperators

abbrev Odd (N:ℕ):=Label N→R N
abbrev E (N:ℕ):=BMNGeneric.E (R N) (Odd N)
abbrev A (N:ℕ):=BMNGeneric.A (R N) (Ix N) (Odd N)
abbrev EndA (N:ℕ):=BMNGeneric.EndA (R N) (Ix N) (Odd N)

def basis (N:ℕ) (j:Label N):Odd N:=Pi.single j 1
def ψ (N:ℕ) (j:Label N):E N:=ExteriorAlgebra.ι (R N) (basis N j)
def qcov (N:ℕ):Module.Dual (R N) (Odd N) where
  toFun v:=∑j,qPsi N j*v j
  map_add' u v:=by simp [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a v:=by
    simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [RingHom.id_apply]
    ring
def fvec (N:ℕ) (c:Ix N):Odd N:=fun j=>fCoeff N c j
def Q (N:ℕ):EndA N:=BMNGeneric.Q (qcov N) (fvec N)

theorem source_covector_nilpotent (N:ℕ) (c:Ix N):qcov N (fvec N c)=0:=genuine_color_nilpotency c
theorem matrix_Q_nilpotent (N:ℕ):Q N*Q N=0 :=
  BMNGeneric.Q_nilpotent (qcov N) (fvec N) (source_covector_nilpotent N)

lemma qcov_read (N:ℕ) (j:Label N):qcov N (basis N j)=qPsi N j := by
  simp [qcov,basis,Pi.single_apply,mul_ite]

theorem Q_ψ_read (N:ℕ) (j:Label N):
    Q N (Finsupp.single 0 (ψ N j))=Finsupp.single 0 (algebraMap (R N) (E N) (qPsi N j)):=by
  rw [Q,BMNGeneric.Q_read]
  simp [BMNGeneric.K,ψ,CliffordAlgebra.contractLeft_ι,qcov_read]

theorem Q_φ_read (N:ℕ) (j:Label N):
    Q N (Finsupp.single 0 (algebraMap (R N) (E N) (MvPolynomial.X j)))=0:=by
  rw [Q,BMNGeneric.Q_read]
  simp [BMNGeneric.K,CliffordAlgebra.contractLeft_algebraMap]

theorem Q_f_read (N:ℕ) (c:Ix N):
    Q N (Finsupp.single (Finsupp.single c 1) 1)=
      Finsupp.single 0 (∑j:Label N,fCoeff N c j • ψ N j):=by
  rw [Q,BMNGeneric.Q_read]
  have E:BMNGeneric.K (qcov N) (1:E N)=0:=CliffordAlgebra.contractLeft_one _ _
  rw [E,Finsupp.single_zero,zero_add,sum_eq_single c]
  · simp only [Finsupp.single_eq_same,Nat.cast_one,one_smul,BMNGeneric.drop,tsub_self]
    change Finsupp.single 0 (ExteriorAlgebra.ι (R N) (fvec N c)*1)=_
    rw [mul_one]
    congr 1
    simp_rw [ψ,←map_smul,←map_sum]
    congr 1
    funext j
    simp [fvec,basis,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  · intro j _ Hj
    simp [Finsupp.single_eq_of_ne Hj]
  · simp

#print axioms matrix_Q_nilpotent
#print axioms Q_ψ_read
#print axioms Q_φ_read
#print axioms Q_f_read
end AdS5CFT4.SUSY.BMNMatrix
