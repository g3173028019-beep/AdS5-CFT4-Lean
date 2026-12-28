import AdS5CFT4.Protected.AnalyticSuperPropagator
import Mathlib.Tactic.NoncommRing
/-! Rank-two internal odd directions in the same null Lorentz
row/column of analytic superspace. Actual exterior algebra quartic
coefficient and mixed determinant, needed for the spin-(1,1)
descendant. No commuting nilpotent variables are substituted for
the odd variables. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open Matrix AdS5CFT4.SUSY
def e(i:Fin 4):G:=ExteriorAlgebra.ι ℂ (rBasis i)
def top:G:=e 0*e 1*(e 2*e 3)
def W(B:M):G:=B 0 0 • (e 0*e 2)+B 0 1 • (e 0*e 3)+B 1 0 • (e 1*e 2)+B 1 1 • (e 1*e 3)
def mixedDet(B C:M):ℂ:=B 0 0*C 1 1+B 1 1*C 0 0-B 0 1*C 1 0-B 1 0*C 0 1
lemma eanti(i j:Fin 4):e i*e j= -(e j*e i):=anti _ _
lemma esq(i:Fin 4):e i*e i=0:=ExteriorAlgebra.ι_sq_zero _
lemma shared_left(i j k:Fin 4):(e i*e j)*(e i*e k)=0:=by
 rw [show (e i*e j)*(e i*e k)=e i*((e j*e i)*e k) by noncomm_ring,eanti j i]
 simp only [neg_mul,mul_neg,←mul_assoc,esq,zero_mul,neg_zero]
lemma shared_right(i j k:Fin 4):(e i*e k)*(e j*e k)=0:=by
 rw [show (e i*e k)*(e j*e k)=e i*((e k*e j)*e k) by noncomm_ring,eanti k j]
 simp only [neg_mul,mul_neg,mul_assoc,esq,mul_zero,neg_zero]
lemma aD:(e 0*e 2)*(e 1*e 3)= -top:=by
 rw [show (e 0*e 2)*(e 1*e 3)=e 0*(e 2*e 1)*e 3 by noncomm_ring,eanti 2 1]
 unfold top;noncomm_ring
lemma Da:(e 1*e 3)*(e 0*e 2)= -top:=by
 rw [show (e 1*e 3)*(e 0*e 2)=e 1*(e 3*e 0)*e 2 by noncomm_ring,eanti 3 0,
     show e 1* (-(e 0*e 3))*e 2= -((e 1*e 0)*(e 3*e 2)) by noncomm_ring,eanti 1 0,eanti 3 2]
 unfold top;noncomm_ring
lemma bC:(e 0*e 3)*(e 1*e 2)=top:=by
 rw [show (e 0*e 3)*(e 1*e 2)=e 0*(e 3*e 1)*e 2 by noncomm_ring,eanti 3 1,
     show e 0 * -(e 1*e 3)*e 2=-(e 0*e 1*(e 3*e 2)) by noncomm_ring,eanti 3 2]
 unfold top;noncomm_ring
lemma Cb:(e 1*e 2)*(e 0*e 3)=top:=by
 rw [show (e 1*e 2)*(e 0*e 3)=e 1*(e 2*e 0)*e 3 by noncomm_ring,eanti 2 0,
     show e 1 * -(e 0*e 2)*e 3= -((e 1*e 0)*(e 2*e 3)) by noncomm_ring,eanti 1 0]
 unfold top;noncomm_ring
theorem products(B C:M):W B*W C=-(mixedDet B C) • top:=by
 unfold W
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,shared_left,shared_right,aD,Da,bC,Cb,smul_zero,add_zero,zero_add]
 simp only [smul_neg,←neg_smul,←add_smul]
 congr 1
 unfold mixedDet
 ring
theorem square(B:M):W B*W B=(-2*B.det) • top:=by
 rw [products]
 have E:mixedDet B B=2*B.det:=by rw [Matrix.det_fin_two];unfold mixedDet;ring
 rw [E];rw [neg_mul]
lemma top_left0(j:Fin 4):(e 0*e j)*top=0:=by
 unfold top
 rw [show (e 0*e j)*(e 0*e 1*(e 2*e 3))=((e 0*e j)*(e 0*e 1))*(e 2*e 3) by noncomm_ring,
    shared_left,zero_mul]
lemma top_left1(j:Fin 4):(e 1*e j)*top=0:=by
 unfold top;rw [eanti 0 1]
 rw [show (e 1*e j)*(-(e 1*e 0)*(e 2*e 3))= -(((e 1*e j)*(e 1*e 0))*(e 2*e 3)) by noncomm_ring,
    shared_left,zero_mul,neg_zero]
lemma Wtop(B:M):W B*top=0:=by
 unfold W
 simp only [add_mul,smul_mul_assoc,top_left0,top_left1,smul_zero,add_zero]
lemma cube(B:M):W B*(W B*W B)=0:=by rw [square,mul_smul_comm,Wtop,smul_zero]
def topRead(F:G):G:=SUSY.insert (rCovector 3) (SUSY.insert (rCovector 2) (read 0 1 F))
theorem read_top:topRead top=(1:G):=by
 unfold topRead read top e SUSY.insert
 simp only [mul_assoc,CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,rCovector,rBasis,
  LinearMap.proj_apply,Pi.single_apply,zero_smul,one_smul,zero_sub,sub_zero,zero_mul,mul_zero,map_sub,map_neg,
  map_zero,map_smul,neg_zero, neg_neg]
 norm_num [Algebra.algebraMap_eq_smul_one,CliffordAlgebra.contractLeft_one]
def lambdaRow:GM:=!![e 0,e 1;0,0]
def piColumn:GM:=!![e 2,0;e 3,0]
def fullSchur(x B:M):GM:=evenMap x-lambdaRow*evenMap B*piColumn
theorem full_correction(B:M):(lambdaRow*evenMap B*piColumn)=Matrix.single 0 0 (W B):=by
 ext i j;fin_cases i <;>fin_cases j <;>
  simp [lambdaRow,piColumn,evenMap,Matrix.mul_apply,Matrix.vecMul,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_two,Matrix.single_apply,W,Algebra.algebraMap_eq_smul_one,
   mul_smul_comm,smul_mul_assoc,mul_add,add_mul] <;>abel
theorem full_determinant(x B:M):det2 (fullSchur x B)=A x.det-(x 1 1) • W B:=by
 unfold fullSchur;rw [full_correction]
 unfold det2 evenMap
 norm_num [Matrix.sub_apply,Matrix.single_apply]
 rw [sub_mul,←map_mul,←map_mul,Matrix.det_fin_two,map_sub]
 have F:W B*A (x 1 1)=(x 1 1) • W B:=by rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]
 rw [F];abel
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.products
#print axioms AdS5CFT4.Protected.Analytic.full_determinant
