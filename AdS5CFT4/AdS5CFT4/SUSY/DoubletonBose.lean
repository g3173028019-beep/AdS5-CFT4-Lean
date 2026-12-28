import AdS5CFT4.SUSY.DoubletonPrimary
/-! Genuine tensor factor interchange of the two scalar singleton
states, not a postulated parity label for the spin. The physical
cyclic length-two scalar projection keeps even spin. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
open scoped TensorProduct
lemma rev_val(l:ℕ)(k:Fin (l+1)):((Fin.revPerm k:Fin (l+1)):ℕ)=l-k.val:=by simp [Fin.revPerm,Fin.rev]
lemma primary_sign_rev(l:ℕ)(k:Fin (l+1)):
 (-1:ℂ)^(l-k.val)=(-1:ℂ)^l*(-1:ℂ)^k.val:=by
 rw [←pow_add,show l+k.val=(l-k.val)+2*k.val by have H:=k.isLt;omega,pow_add,pow_mul]
 norm_num
theorem primaryCoeff_rev(l:ℕ)(k:Fin (l+1)):
 primaryCoeff l (Fin.revPerm k)=(-1:ℂ)^l*primaryCoeff l k:=by
 unfold primaryCoeff
 rw [rev_val,show l-(l-k.val)=k.val by have H:=k.isLt;omega,primary_sign_rev,
   mul_comm (((l-k.val).factorial:ℂ)^2) ((k.val.factorial:ℂ)^2),mul_div_assoc]
def pairSwap:DoubleFock≃ₗ[ℂ]DoubleFock:=TensorProduct.comm ℂ Fock Fock
lemma pairSwap_col(s t:Finset (Fin 4))(n m:ℕ):
 pairSwap (colPair s t n m)=colPair t s m n:=by simp [pairSwap,colPair]
theorem primary_swap(s t:Finset (Fin 4))(l:ℕ):
 pairSwap (doublePrimary s t l)=(-1:ℂ)^l • doublePrimary t s l:=by
 unfold doublePrimary degreeVec
 simp only [map_sum,map_smul,pairSwap_col]
 calc
  _=∑k:Fin (l+1),primaryCoeff l (Fin.revPerm k) •
      colPair t s (l-(Fin.revPerm k).val) (Fin.revPerm k).val:=
     (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (l+1)))
       (fun k=>primaryCoeff l k • colPair t s (l-k.val) k.val)).symm
  _=_:=by
   rw [Finset.smul_sum]
   apply sum_congr rfl;intro k hk
   rw [primaryCoeff_rev,rev_val,show l-(l-k.val)=k.val by have H:=k.isLt;omega,smul_smul]
def cyclicScalar(s:Finset (Fin 4))(l:ℕ):DoubleFock:=
 (1/2:ℂ) • (doublePrimary s s l+pairSwap (doublePrimary s s l))
theorem cyclic_even(s:Finset (Fin 4))(m:ℕ):cyclicScalar s (2*m)=doublePrimary s s (2*m):=by
 rw [cyclicScalar,primary_swap,pow_mul]
 norm_num [one_smul]
 module
theorem cyclic_odd(s:Finset (Fin 4))(m:ℕ):cyclicScalar s (2*m+1)=0:=by
 rw [cyclicScalar,primary_swap]
 have H:(-1:ℂ)^(2*m+1)= -1:=by rw [pow_succ,pow_mul];norm_num
 rw [H]
 apply doubleBasis.repr.injective
 ext p
 simp only [map_smul,map_add,map_zero,Finsupp.smul_apply,Finsupp.add_apply,Finsupp.zero_apply,smul_eq_mul]
 ring
#print axioms primaryCoeff_rev
#print axioms primary_swap
#print axioms cyclic_even
#print axioms cyclic_odd
end AdS5CFT4.SUSY.Singleton
