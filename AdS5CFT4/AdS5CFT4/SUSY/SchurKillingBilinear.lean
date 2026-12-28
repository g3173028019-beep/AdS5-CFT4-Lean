import AdS5CFT4.SUSY.SchurIIBKillingPatch
/-! Actual spinor bilinear algebra shared by the Lorentzian AdS5 and
Riemannian S5 Killing fields. Matrix entries act on the literal finite
spinors; no independently postulated supercharge closure. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SpinBilinear
variable {n:Type*} [Fintype n] [DecidableEq n]
abbrev Vec(n:Type*):=n→ℂ
abbrev Mat(n:Type*):=Matrix n n ℂ

def pair(u v:Vec n)(A:Mat n):ℂ:=∑i,∑j,star (u i)*A i j*v j
def form(u v:Vec n):Mat n→ₗ[ℂ]ℂ where
 toFun:=pair u v
 map_add':=by
  intro A B
  simp [pair,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
 map_smul':=by
  intro z A
  change pair u v (z • A)=z*pair u v A
  unfold pair
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl;intro i hi
  apply Finset.sum_congr rfl;intro j hj
  ring
@[simp] lemma form_apply(u v:Vec n)(A:Mat n):form u v A=pair u v A:=rfl
lemma pair_smul(u v:Vec n)(z:ℂ)(A:Mat n):pair u v (z • A)=z*pair u v A:=by exact (form u v).map_smul z A
lemma pair_add(u v:Vec n)(A B:Mat n):pair u v (A+B)=pair u v A+pair u v B:=by exact (form u v).map_add A B
lemma pair_sub(u v:Vec n)(A B:Mat n):pair u v (A-B)=pair u v A-pair u v B:=by exact (form u v).map_sub A B
lemma pair_neg(u v:Vec n)(A:Mat n):pair u v (-A)= -pair u v A:=by exact (form u v).map_neg A
lemma pair_sum{ι:Type*}[Fintype ι](u v:Vec n)(A:ι→Mat n):pair u v (∑i,A i)=∑i,pair u v (A i):=by
 exact map_sum (form u v) A Finset.univ
lemma left_mul(u v:Vec n)(A B:Mat n):
 pair (B*ᵥu) v A=pair u v (Bᴴ*A):=by
 simp only [pair,Matrix.mulVec,dotProduct,Matrix.mul_apply,star_sum,star_mul,
  Matrix.conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
 have E:(∑i:n,∑j:n,∑k:n,star (u k)*star (B i k)*A i j*v j)=
         ∑k:n,∑j:n,∑i:n,star (u k)*star (B i k)*A i j*v j:=by
  calc
   _=∑i:n,∑k:n,∑j:n,star (u k)*star (B i k)*A i j*v j:=by
    apply Finset.sum_congr rfl;intro i hi;rw [Finset.sum_comm]
   _=∑k:n,∑i:n,∑j:n,star (u k)*star (B i k)*A i j*v j:=by rw [Finset.sum_comm]
   _=_:=by apply Finset.sum_congr rfl;intro k hk;rw [Finset.sum_comm]
 rw [E]
 apply Finset.sum_congr rfl;intro i hi
 apply Finset.sum_congr rfl;intro j hj
 apply Finset.sum_congr rfl;intro k hk
 ring
lemma right_mul(u v:Vec n)(A B:Mat n):
 pair u (B*ᵥv) A=pair u v (A*B):=by
 simp only [pair,Matrix.mulVec,dotProduct,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
 apply Finset.sum_congr rfl;intro i hi
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro j hj
 apply Finset.sum_congr rfl;intro k hk
 ring
lemma pair_left_smul(u v:Vec n)(z:ℂ)(A:Mat n):
 pair (z • u) v A=star z*pair u v A:=by
 unfold pair
 simp only [Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i hi
 apply Finset.sum_congr rfl;intro j hj
 ring
lemma pair_right_smul(u v:Vec n)(z:ℂ)(A:Mat n):
 pair u (z • v) A=z*pair u v A:=by
 unfold pair
 simp_rw [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i hi
 apply Finset.sum_congr rfl;intro j hj
 ring
lemma pair_left_add(u u' v:Vec n)(A:Mat n):
 pair (u+u') v A=pair u v A+pair u' v A:=by
 simp [pair,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
lemma pair_right_add(u v v':Vec n)(A:Mat n):
 pair u (v+v') A=pair u v A+pair u v' A:=by
 simp [pair,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma pair_left_sub(u u' v:Vec n)(A:Mat n):
 pair (u-u') v A=pair u v A-pair u' v A:=by
 simp [pair,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
lemma pair_right_sub(u v v':Vec n)(A:Mat n):
 pair u (v-v') A=pair u v A-pair u v' A:=by
 simp [pair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
theorem pair_derivative{u v:ℝ→Vec n}{du dv:Vec n}{t:ℝ}
 (hu:HasDerivAt u du t)(hv:HasDerivAt v dv t)(A:Mat n):
 HasDerivAt (fun s=>pair (u s) (v s) A) (pair du (v t) A+pair (u t) dv A) t:=by
 have E(i j:n):HasDerivAt (fun s=>star (u s i)*A i j*v s j)
   (star (du i)*A i j*v t j+star (u t i)*A i j*dv j) t:=by
  have U:=hasDerivAt_pi.mp hu i
  have V:=hasDerivAt_pi.mp hv j
  have UC:HasDerivAt (fun s:ℝ=>star (u s i)) (star (du i)) t:=
   (Complex.conjCLE :ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt t U
  exact (UC.mul_const (A i j)).mul V
 unfold pair
 rw [←Finset.sum_add_distrib]
 simp_rw [←Finset.sum_add_distrib]
 convert (HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ) (fun j _=>E i j))) using 1
 ext s
 simp only [Finset.sum_apply]
#print axioms left_mul
#print axioms right_mul
#print axioms pair_derivative
end AdS5CFT4.SUSY.SpinBilinear
