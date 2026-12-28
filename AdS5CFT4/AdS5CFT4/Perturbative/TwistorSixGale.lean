import AdS5CFT4.Perturbative.TwistorFiveCofactor
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! # Actual six-twistor cofactor matrix and its two-dimensional Gale form.
Take the determinant of the literal 6×6 matrix with first two
coordinate covector rows and final four physical twistor rows.
Expansion of those first two rows gives exactly the signed five-column
cofactors of the omitted twistor. On the actual nonzero four-twistor
pivot, its kernel is determined by two remaining coordinates; this
proves the decomposable two-row form, not just an assumed Plücker
identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Matrix Finset
open scoped Matrix
abbrev Six:=Fin 6→Fin 4→ℂ
def deleted (z:Six) (i:Fin 6):Five:=fun j=>z (i.succAbove j)
def cov6 (i:Fin 6):Fin 6→ℂ:=fun k=>if k=i then 1 else 0
def extended (z:Six) (i j:Fin 6):Matrix (Fin 6) (Fin 6) ℂ:=
  fun r k=>Fin.cases (cov6 i k) (Fin.cases (cov6 j k) (z k)) r
def gale (z:Six) (i j:Fin 6):ℂ:=(extended z i j).det
theorem gale_diag (z:Six) (i:Fin 6):gale z i i=0:=by
  unfold gale
  apply det_zero_of_row_eq (i:=0) (j:=1) (by decide)
  rfl
theorem gale_skew (z:Six) (i j:Fin 6):gale z i j= -gale z j i:=by
  have E:extended z i j=(extended z j i).submatrix (Equiv.swap (0:Fin 6) 1) id:=by
    ext r k
    fin_cases r <;>rfl
  unfold gale
  rw [E,det_permute,Equiv.Perm.sign_swap (by decide : (0:Fin 6)≠1)]
  simp
theorem gale_deleted (z:Six) (i:Fin 6) (j:Fin 5):
    gale z i (i.succAbove j)=(-1:ℂ)^i.val*cofactor (deleted z i) j:=by
  unfold gale
  rw [det_succ_row_zero]
  have E:(∑ k:Fin 6,(-1:ℂ)^k.val*(extended z i (i.succAbove j)) 0 k*
    ((extended z i (i.succAbove j)).submatrix Fin.succ k.succAbove).det)=
      (-1:ℂ)^i.val*((extended z i (i.succAbove j)).submatrix Fin.succ i.succAbove).det:=by
    simp [extended,cov6,mul_ite]
  rw [E]
  have D:(∑k:Fin 5,(-1:ℂ)^k.val*
      ((extended z i (i.succAbove j)).submatrix Fin.succ i.succAbove) 0 k*
      ((((extended z i (i.succAbove j)).submatrix Fin.succ i.succAbove).submatrix Fin.succ k.succAbove)).det)=
      (-1:ℂ)^j.val*(fiveMinor (deleted z i) j).det:=by
    simp only [submatrix_apply,extended,Fin.cases_succ,Fin.cases_zero,cov6,Fin.succAbove_right_inj,mul_ite,mul_one,mul_zero,zero_mul]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    rfl
  rw [det_succ_row_zero]
  exact congrArg (fun t:ℂ=>(-1:ℂ)^i.val*t) D
theorem gale_annihilates (z:Six) (i:Fin 6) (r:Fin 4):
    ∑j:Fin 6,gale z i j*z j r=0:=by
  rw [Fin.sum_univ_succAbove _ i,gale_diag,zero_mul,zero_add]
  simp only [gale_deleted,mul_assoc,←mul_sum]
  change (-1:ℂ)^i.val*(∑j:Fin 5,cofactor (deleted z i) j*deleted z i j r)=0
  rw [cofactor_relation_row,mul_zero]
def first4 (i:Fin 4):Fin 6:=i.castSucc.castSucc
def pivot (z:Six):Matrix (Fin 4) (Fin 4) ℂ:=fun r j=>z (first4 j) r
theorem gale_pivot (z:Six):gale z 4 5=(pivot z).det:=by
  have E:(4:Fin 6).succAbove (4:Fin 5)=5:=rfl
  rw [←E,gale_deleted]
  unfold cofactor
  norm_num
  have F:fiveMinor (deleted z 4) 4=pivot z:=by
    ext r j
    fin_cases j <;>rfl
  rw [F]
theorem pivot_kernel_zero (z:Six) (P:(pivot z).det≠0) (w:Fin 6→ℂ)
    (K:∀r:Fin 4,∑j:Fin 6,w j*z j r=0) (W4:w 4=0) (W5:w 5=0):w=0:=by
  let w₀:=fun j:Fin 4=>w (first4 j)
  have H:pivot z*ᵥw₀=0:=by
    funext r
    have E:=K r
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at E
    change (∑j:Fin 4,w (first4 j)*z (first4 j) r)+w 4*z 4 r+w 5*z 5 r=0 at E
    simp only [W4,W5,zero_mul,add_zero] at E
    simpa only [mulVec,dotProduct,pivot,w₀,Pi.zero_apply,mul_comm] using E
  have T:w₀=0:=by
    by_contra N
    exact P ((Matrix.exists_mulVec_eq_zero_iff (M:=pivot z)).mp ⟨w₀,N,H⟩)
  funext j
  have G (k:Fin 4):w (first4 k)=0:=congrFun T k
  fin_cases j
  · exact G 0
  · exact G 1
  · exact G 2
  · exact G 3
  · exact W4
  · exact W5
set_option backward.isDefEq.respectTransparency false in
theorem actual_gale_decomposition (z:Six) (P:(pivot z).det≠0) (i j:Fin 6):
    gale z i j=(gale z 4 i*gale z 5 j-gale z 5 i*gale z 4 j)/gale z 4 5:=by
  let c:=gale z 4 5
  have C:c≠0:=by unfold c;rw [gale_pivot];exact P
  have E:gale z 5 4= -c:=gale_skew z 5 4
  let w:=fun j:Fin 6=>gale z i j-(gale z 4 i*gale z 5 j-gale z 5 i*gale z 4 j)/c
  have K (r:Fin 4):∑j:Fin 6,w j*z j r=0:=by
    simp only [w,sub_mul,sub_div,div_eq_mul_inv,mul_assoc,sum_sub_distrib]
    have H (k:Fin 6):∑j:Fin 6,gale z k j*(c⁻¹*z j r)=0:=by
      calc
        _=c⁻¹*∑j:Fin 6,gale z k j*z j r:=by rw [mul_sum];apply sum_congr rfl;intro j _;ring
        _=0:=by rw [gale_annihilates,mul_zero]
    simp only [←mul_sum,H,gale_annihilates,mul_zero,sub_zero]
  have W4:w 4=0:=by
    change gale z i 4-(gale z 4 i*gale z 5 4-gale z 5 i*gale z 4 4)/c=0
    rw [gale_diag,E,gale_skew z i 4,mul_zero,sub_zero,mul_neg,neg_div,mul_div_cancel_right₀ _ C,sub_self]
  have W5:w 5=0:=by
    change gale z i 5-(gale z 4 i*gale z 5 5-gale z 5 i*c)/c=0
    rw [gale_diag,gale_skew z i 5,mul_zero,zero_sub,neg_div,mul_div_cancel_right₀ _ C,sub_self]
  have T:w j=0:=congrFun (pivot_kernel_zero z P w K W4 W5) j
  exact sub_eq_zero.mp T
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.gale_deleted
#print axioms AdS5CFT4.Perturbative.Twistor.actual_gale_decomposition
