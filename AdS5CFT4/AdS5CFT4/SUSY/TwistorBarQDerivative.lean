import AdS5CFT4.Perturbative.TwistorFiveCofactor
/-! Bosonic partial derivatives of the literal five-twistor
cofactor. Replacing a physical row by a coordinate covector
is the actual determinant first variation. The resulting
cofactor derivative is skew in its two external labels.
This is the missing conjugate odd Ward direction, distinct
from the earlier common odd translation. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwistorBarQ
open Matrix Finset AdS5CFT4.Perturbative.Twistor
def cov(i:Fin 5):Fin 5→ℂ:=fun k=>if k=i then 1 else 0
def extend(z:Five)(i:Fin 5):Matrix (Fin 5) (Fin 5) ℂ:=fun r k=>Fin.cases (cov i k) (z k) r
def dcMat(z:Five)(a:Fin 4)(i j:Fin 5):Matrix (Fin 5) (Fin 5) ℂ:=
 (extend z i).updateRow a.succ (cov j)
def dc(z:Five)(a:Fin 4)(i j:Fin 5):ℂ:=(dcMat z a i j).det
lemma extend_det(z:Five)(i:Fin 5):(extend z i).det=cofactor z i:=by
 rw [det_succ_row_zero]
 simp [extend,cov,cofactor,mul_ite]
 rfl
lemma dc_diag(z:Five)(a:Fin 4)(i:Fin 5):dc z a i i=0:=by
 unfold dc
 apply det_zero_of_row_eq (i:=0) (j:=a.succ) (Fin.succ_ne_zero a).symm
 funext k
 simp [dcMat,extend,Matrix.updateRow_apply,Fin.succ_ne_zero,(Fin.succ_ne_zero a).symm]
theorem dc_skew(z:Five)(a:Fin 4)(i j:Fin 5):dc z a i j= -dc z a j i:=by
 have H:dcMat z a i j=(dcMat z a j i).submatrix (Equiv.swap (0:Fin 5) a.succ) id:=by
  ext r k
  refine Fin.cases ?_ (fun b=>?_) r
  · simp [dcMat,Matrix.updateRow_apply,extend,Fin.succ_ne_zero,(Fin.succ_ne_zero a).symm]
  · by_cases h:b=a
    · subst b;simp [dcMat,Matrix.updateRow_apply,extend,Fin.succ_ne_zero,(Fin.succ_ne_zero a).symm]
    · have H:b.succ≠a.succ:=fun E=>h (Fin.succ_inj.mp E)
      simp [dcMat,Matrix.updateRow_apply,extend,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b) H,H]
 unfold dc
 rw [H,det_permute,Equiv.Perm.sign_swap (Fin.succ_ne_zero a).symm]
 simp
def perturb(z:Five)(a:Fin 4)(j:Fin 5)(t:ℂ):Five:=fun k r=>z k r+if r=a∧k=j then t else 0
theorem actual_cofactor_direction(z:Five)(a:Fin 4)(i j:Fin 5)(t:ℂ):
 cofactor (perturb z a j t) i=cofactor z i+t*dc z a i j:=by
 have H:extend (perturb z a j t) i=(extend z i).updateRow a.succ ((fun k=>z k a)+t • cov j):=by
  ext r k
  refine Fin.cases ?_ (fun b=>?_) r
  · simp [extend,Matrix.updateRow_apply,Fin.succ_ne_zero,(Fin.succ_ne_zero a).symm]
  · by_cases h:b=a
    · subst b;simp [extend,perturb,cov,Matrix.updateRow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
    · have H:b.succ≠a.succ:=fun E=>h (Fin.succ_inj.mp E)
      simp [extend,perturb,Matrix.updateRow_apply,H,h]
 rw [←extend_det,H,det_updateRow_add,det_updateRow_smul]
 have E:(extend z i).updateRow a.succ (fun k=>z k a)=extend z i:=by
  ext r k
  by_cases h:r=a.succ
  · subst r;simp [extend,Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply,h]
 rw [E,extend_det,dc,dcMat]
/-- Differentiate the true five-column dependence, not an assumed
identity for the inverse-cofactor chart. The quadratic term vanishes
because dc_jj=0; evaluating the actual affine family at t=1 suffices. -/
theorem differentiated_relation(z:Five)(a r:Fin 4)(j:Fin 5):
 (∑i:Fin 5,dc z a i j*z i r)= -(if r=a then cofactor z j else 0):=by
 have H:=cofactor_relation_row (perturb z a j 1) r
 simp only [actual_cofactor_direction,one_mul,perturb] at H
 have E(i:Fin 5):
  (cofactor z i+dc z a i j)*(z i r+if r=a∧i=j then 1 else 0)=
   cofactor z i*z i r+dc z a i j*z i r+(if i=j then if r=a then cofactor z j else 0 else 0):=by
  by_cases h:i=j
  · subst i
    by_cases k:r=a <;>simp [k,dc_diag] <;>ring
  · simp [h]
    ring
 simp_rw [E,Finset.sum_add_distrib] at H
 simp only [cofactor_relation_row,zero_add,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
 exact eq_neg_of_add_eq_zero_left H
#print axioms extend_det
#print axioms dc_skew
#print axioms actual_cofactor_direction
#print axioms differentiated_relation
end AdS5CFT4.SUSY.TwistorBarQ
