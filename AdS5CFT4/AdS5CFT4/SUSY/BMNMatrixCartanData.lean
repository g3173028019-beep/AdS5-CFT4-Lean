import AdS5CFT4.SUSY.BMNMatrixSUTraceComplex
import AdS5CFT4.SUSY.BMNMatrixSourceRead
import Mathlib.Algebra.MvPolynomial.Eval
/-! A genuine commuting traceless Cartan evaluation and
one-fermion covector for every finite N. This will distinguish
a selected simple 1/16-BPS graviton-type multitrace class
from exacts in the actual classical matrix complex. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset Matrix
open scoped Classical BigOperators
def dir {N:ℕ} (i:Fin N):ℂ:=(if i.val=0 then 1 else 0)-(if i.val=1 then 1 else 0)
def cartan (N:ℕ) (p:Label N):ℂ:=if p.1=0∧p.2.1=p.2.2 then dir p.2.1 else 0
def ev (N:ℕ):R N→+*ℂ:=MvPolynomial.eval (cartan N)

lemma dir_sum {N:ℕ} (H:2≤N):(∑i:Fin N,dir i)=0 := by
  let i0:Fin N:=⟨0,by omega⟩
  let i1:Fin N:=⟨1,by omega⟩
  have P (i:Fin N):i.val=0↔i=i0:=by change i.val=i0.val↔i=i0;exact Fin.ext_iff.symm
  have J (i:Fin N):i.val=1↔i=i1:=by change i.val=i1.val↔i=i1;exact Fin.ext_iff.symm
  unfold dir
  simp_rw [P,J]
  simp [sum_sub_distrib]

lemma dir_square_sum {N:ℕ} (H:2≤N):(∑i:Fin N,dir i*dir i)=2 := by
  let i0:Fin N:=⟨0,by omega⟩
  let i1:Fin N:=⟨1,by omega⟩
  have P (i:Fin N):i.val=0↔i=i0:=by change i.val=i0.val↔i=i0;exact Fin.ext_iff.symm
  have J (i:Fin N):i.val=1↔i=i1:=by change i.val=i1.val↔i=i1;exact Fin.ext_iff.symm
  have E (i:Fin N):dir i*dir i=(if i=i0 then 1 else 0)+(if i=i1 then 1 else 0):=by
    unfold dir
    simp only [P,J]
    have M:i0≠i1:=by intro E;have W:=congrArg Fin.val E;norm_num [i0,i1] at W
    by_cases h:i=i0
    · subst i;simp [M]
    · by_cases j:i=i1 <;> simp [h,j,Ne.symm M]
  simp only [E,sum_add_distrib,sum_ite_eq',sum_ite_eq,mem_univ,if_true]
  norm_num

lemma ev_phi (N:ℕ) (m:Fl) (i j:Fin N):
    ev N (φ N m i j)=cartan N (m,i,j):=by simp [ev,φ]

lemma all_ev_qPsi (N:ℕ) (p:Label N):ev N (qPsi N p)=0:=by
  rcases p with ⟨m,i,j⟩
  unfold qPsi entry qMat br
  simp only [Matrix.sub_apply,Matrix.mul_apply,map_sub,map_sum,map_mul,ev_phi]
  fin_cases m <;> simp [cartan]

def probeCov (N:ℕ):Module.Dual (R N) (Odd N) where
  toFun v:=∑i:Fin N,MvPolynomial.C (dir i)*v (1,i,i)
  map_add' a b:=by simp [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' r v:=by
    simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [RingHom.id_apply]
    ring

lemma ev_cov_zero (N:ℕ) (v:Odd N):ev N (qcov N v)=0 := by
  change ev N (∑j,qPsi N j*v j)=0
  simp [map_sum,map_mul,all_ev_qPsi]

lemma ev_fCoeff_probe_zero (N:ℕ) (c:Ix N):ev N (probeCov N (fvec N c))=0 := by
  rcases c with ⟨a,b⟩
  change ev N (∑i:Fin N,MvPolynomial.C (dir i)*fCoeff N (a,b) (1,i,i))=0
  simp only [map_sum,map_mul,fCoeff_entry,map_sub,apply_ite (ev N),ev_phi]
  simp [ev,cartan]

lemma probe_read (N:ℕ) (m:Fl) (i j:Fin N):
    ev N (probeCov N (basis N (m,i,j)))=if m=1∧i=j then dir i else 0 := by
  unfold probeCov basis
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Prod.mk.injEq,ev,map_sum,map_mul,
    MvPolynomial.eval_C,mul_ite,mul_one,mul_zero]
  by_cases H:m=1
  · subst m
    by_cases J:i=j
    · subst j
      simp [apply_ite (MvPolynomial.eval (cartan N))]
    · have E(k:Fin N):¬(k=i∧k=j):=fun C=>J (C.1.symm.trans C.2)
      simp [J,E,apply_ite (MvPolynomial.eval (cartan N))]
  · simp [H,Ne.symm H]

#print axioms dir_sum
#print axioms dir_square_sum
#print axioms all_ev_qPsi
#print axioms ev_fCoeff_probe_zero
#print axioms probe_read
end AdS5CFT4.SUSY.BMNMatrix
