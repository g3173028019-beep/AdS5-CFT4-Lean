import AdS5CFT4.SUSY.SingletonBargmannGram

/-! True sesquilinearity, Hermiticity and the basis-to-all-states
adjoint criterion for the actual finite-support Bargmann Gram.
This allows subsequent adjoint checks to use occupations without
restricting the states on which they hold. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

lemma gram_extend(u v:Fock)(T:Finset Occupation)
 (h:(basis.repr u).support⊆T):
 gram u v=∑i∈T,(gramWeight i:ℂ)*star (basis.repr u i)*basis.repr v i:=by
 unfold gram
 apply sum_subset h
 intro i _ hi
 rw [Finsupp.notMem_support_iff.mp hi,star_zero,mul_zero,zero_mul]

theorem gram_hermitian(u v:Fock):star (gram u v)=gram v u:=by
 let T:Finset Occupation:=(basis.repr u).support∪(basis.repr v).support
 rw [gram_extend u v T subset_union_left,gram_extend v u T subset_union_right]
 simp only [Complex.star_def,map_sum,map_mul,Complex.conj_ofReal,Complex.conj_conj]
 apply sum_congr rfl
 intro i _
 ring

theorem gram_add_left(u v w:Fock):gram (u+v) w=gram u w+gram v w:=by
 have H:=congrArg (starRingEnd ℂ) (gram_add_right w u v)
 simpa only [starRingEnd_apply,gram_hermitian,map_add] using H

theorem gram_smul_left(z:ℂ)(u v:Fock):gram (z • u) v=star z*gram u v:=by
 have H:=congrArg (starRingEnd ℂ) (gram_smul_right z v u)
 simpa only [starRingEnd_apply,gram_hermitian,map_mul] using H

def gramRight(u:Fock):Fock→ₗ[ℂ]ℂ where
 toFun:=gram u
 map_add':=gram_add_right u
 map_smul' z v:=by rw [gram_smul_right];rfl

def Adj(A B:Op):Prop:=∀u v,gram (A u) v=gram u (B v)

theorem adjoint_extend(A B:Op)
 (h:∀s t:Occupation,gram (A (basis s)) (basis t)=gram (basis s) (B (basis t))):
 Adj A B:=by
 have H(s:Occupation):gramRight (A (basis s))=(gramRight (basis s)).comp B:=by
  apply basis.ext
  intro t
  exact h s t
 intro u v
 have K:(gramRight v).comp A=gramRight (B v):=by
  apply basis.ext
  intro t
  have Ht:=LinearMap.congr_fun (H t) v
  change gram (A (basis t)) v=gram (basis t) (B v) at Ht
  have T:=congrArg star Ht
  change gram v (A (basis t))=gram (B v) (basis t)
  simpa only [gram_hermitian] using T
 have R:=LinearMap.congr_fun K u
 change gram v (A u)=gram (B v) u at R
 simpa only [gram_hermitian] using congrArg star R

#print axioms gram_hermitian
#print axioms gram_add_left
#print axioms gram_smul_left
#print axioms adjoint_extend
end AdS5CFT4.SUSY.Singleton
