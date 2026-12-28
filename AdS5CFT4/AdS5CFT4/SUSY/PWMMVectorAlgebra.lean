import AdS5CFT4.SUSY.PWMMFuzzyVector
/-! Genuine spin-1 plus finite-colour orbital representation of the
linear magnetic Hessian. The Gauss/gauge direction is an actual
commutator gradient. The exact identity T²+T=C−grad div gives
the three eigenbranches rather than fitting angular frequencies. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PWMM
open Localization.N1StarFuzzyAlgebra
def gGrad(k:ℕ)(w:Mat k):XYZ k:=fun i=>L k i w
def gDiv(k:ℕ)(a:XYZ k):Mat k:=∑i:Fin 3,L k i (a i)
def orbitalC(k:ℕ)(w:Mat k):Mat k:=L k 0 (L k 0 w)+L k 1 (L k 1 w)+L k 2 (L k 2 w)
def vecC(k:ℕ)(a:XYZ k):XYZ k:=fun i=>orbitalC k (a i)
lemma true_C(k:ℕ)(w:Mat k):orbitalC k w=physicalLap w:=rfl
lemma L01(k:ℕ)(w:Mat k):L k 0 (L k 1 w)-L k 1 (L k 0 w)=Complex.I • L k 2 w:=by
 have H:=ad_Jacobi (J k 0) (J k 1) w
 change _=_
 have C:Localization.RankJumpNahm.comm (J k 0) (J k 1)=Complex.I • J k 2:=true_J_comm k 2
 rw [C,ad_smul] at H
 exact H
lemma L12(k:ℕ)(w:Mat k):L k 1 (L k 2 w)-L k 2 (L k 1 w)=Complex.I • L k 0 w:=by
 have H:=ad_Jacobi (J k 1) (J k 2) w
 have C:Localization.RankJumpNahm.comm (J k 1) (J k 2)=Complex.I • J k 0:=true_J_comm k 0
 rw [C,ad_smul] at H
 exact H
lemma L20(k:ℕ)(w:Mat k):L k 2 (L k 0 w)-L k 0 (L k 2 w)=Complex.I • L k 1 w:=by
 have H:=ad_Jacobi (J k 2) (J k 0) w
 have C:Localization.RankJumpNahm.comm (J k 2) (J k 0)=Complex.I • J k 1:=true_J_comm k 1
 rw [C,ad_smul] at H
 exact H
theorem curl_gradient(k:ℕ)(w:Mat k):curl k (gGrad k w)= -gGrad k w:=by
 funext i
 fin_cases i
 · change Complex.I • (L k 1 (L k 2 w)-L k 2 (L k 1 w))= -L k 0 w
   rw [L12,smul_smul,Complex.I_mul_I,neg_one_smul]
 · change Complex.I • (L k 2 (L k 0 w)-L k 0 (L k 2 w))= -L k 1 w
   rw [L20,smul_smul,Complex.I_mul_I,neg_one_smul]
 · change Complex.I • (L k 0 (L k 1 w)-L k 1 (L k 0 w))= -L k 2 w
   rw [L01,smul_smul,Complex.I_mul_I,neg_one_smul]
theorem actual_gauge_null(k:ℕ)(w:Mat k):linearB k (gGrad k w)=0:=by
 rw [linearB,curl_gradient];abel
theorem curl_square_identity(k:ℕ)(a:XYZ k):
 curl k (curl k a)+curl k a=vecC k a-gGrad k (gDiv k a):=by
 funext i
 fin_cases i
 · change Complex.I • (L k 1 (Complex.I • (L k 0 (a 1)-L k 1 (a 0)))-
       L k 2 (Complex.I • (L k 2 (a 0)-L k 0 (a 2))))+
       Complex.I • (L k 1 (a 2)-L k 2 (a 1)) =
       orbitalC k (a 0)-L k 0 (gDiv k a)
   simp only [map_smul,←smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,
      orbitalC,gDiv,Fin.sum_univ_three,map_add,map_sub]
   rw [show L k 1 (L k 0 (a 1))=L k 0 (L k 1 (a 1))-Complex.I • L k 2 (a 1) by
        rw [sub_eq_iff_eq_add.mp (L01 k (a 1))];abel,
       sub_eq_iff_eq_add.mp (L20 k (a 2))]
   module
 · change Complex.I • (L k 2 (Complex.I • (L k 1 (a 2)-L k 2 (a 1)))-
       L k 0 (Complex.I • (L k 0 (a 1)-L k 1 (a 0))))+
       Complex.I • (L k 2 (a 0)-L k 0 (a 2)) =
       orbitalC k (a 1)-L k 1 (gDiv k a)
   simp only [map_smul,←smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,
      orbitalC,gDiv,Fin.sum_univ_three,map_add,map_sub]
   rw [show L k 2 (L k 1 (a 2))=L k 1 (L k 2 (a 2))-Complex.I • L k 0 (a 2) by
        rw [sub_eq_iff_eq_add.mp (L12 k (a 2))];abel,
       sub_eq_iff_eq_add.mp (L01 k (a 0))]
   module
 · change Complex.I • (L k 0 (Complex.I • (L k 2 (a 0)-L k 0 (a 2)))-
       L k 1 (Complex.I • (L k 1 (a 2)-L k 2 (a 1))))+
       Complex.I • (L k 0 (a 1)-L k 1 (a 0)) =
       orbitalC k (a 2)-L k 2 (gDiv k a)
   simp only [map_smul,←smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,
      orbitalC,gDiv,Fin.sum_univ_three,map_add,map_sub]
   rw [show L k 0 (L k 2 (a 0))=L k 2 (L k 0 (a 0))-Complex.I • L k 1 (a 0) by
        rw [sub_eq_iff_eq_add.mp (L20 k (a 0))];abel,
       sub_eq_iff_eq_add.mp (L12 k (a 1))]
   module
#print axioms curl_gradient
#print axioms actual_gauge_null
#print axioms curl_square_identity
end AdS5CFT4.SUSY.PWMM
