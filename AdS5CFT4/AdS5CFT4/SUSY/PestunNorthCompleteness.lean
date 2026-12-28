import AdS5CFT4.SUSY.PestunNorthAux
/-! Genuine north-pole auxiliary completeness
(Pestun v3 Eq.2.28). The seven signed basis spinors and
one normalized localization spinor resolve the actual
Γ^9=-1 eigenspace. Every matrix entry is measured,
rather than treating rank eight as completeness. -/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.PestunLocal

def bottomOne(i:I8):M:=Matrix.vecMulVec (basis (true,i)) (basis (true,i))
def rev(i:I8):I8:=![0,7,6,5,4,3,2,1] i
def revPerm:Equiv.Perm I8 where
 toFun:=rev
 invFun:=rev
 left_inv:=by intro i;fin_cases i <;>rfl
 right_inv:=by intro i;fin_cases i <;>rfl
lemma actual_rev_succ(i:Fin 7):revPerm i.succ=(auxCoord i).2:=by
 fin_cases i <;>rfl
lemma actual_aux_outer(i:Fin 7):Matrix.vecMulVec (nu0 i) (nu0 i)=bottomOne (auxCoord i).2:=by
 rw [actual_aux_basis]
 ext a b
 simp only [bottomOne,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
 rw [mul_mul_mul_comm,aux_sign_sq,one_mul]
 rfl
theorem actual_basis_completeness:
 ∑i:I8,bottomOne i=(1/2:ℝ) • ((1:M)-gam 8):=by
 ext a b
 rcases a with ⟨u,i⟩;rcases b with ⟨v,j⟩
 cases u <;>cases v <;>by_cases H:i=j <;>
 simp [bottomOne,Matrix.sum_apply,Matrix.vecMulVec_apply,basis,Pi.single_apply,Prod.ext_iff,
  gam,perm,sign,Matrix.one_apply,H,ite_mul,mul_ite] <;>norm_num <;>exact Ne.symm H
theorem actual_north_completeness:
 Matrix.vecMulVec north north + ∑i:Fin 7,Matrix.vecMulVec (nu0 i) (nu0 i)=
 (1/2:ℝ) • ((1:M)-gam 8):=by
 simp_rw [actual_aux_outer,←actual_rev_succ]
 change bottomOne (revPerm 0)+ (∑i:Fin 7,bottomOne (revPerm i.succ))=_
 rw [←Fin.sum_univ_succ (fun j:I8=>bottomOne (revPerm j))]
 rw [Equiv.sum_comp revPerm bottomOne,actual_basis_completeness]
#print axioms actual_basis_completeness
#print axioms actual_north_completeness
end AdS5CFT4.SUSY.PestunLocal
