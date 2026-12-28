import AdS5CFT4.SUSY.FullMixedGram
import AdS5CFT4.SUSY.DerivativeFermionDynamicAdjoint
/-! Arbitrary finite marked mode cutoffs, physical mixed radial adjoints.
No trace-basis Euclidean metric is substituted for this actual Gram. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FullMixed
theorem BC_adjoint{K L N:ℕ}(p:Color K N):Adj (BC (L:=L) p) (BA p):=by
 apply adj_extend
 intro t s x y
 rw [BC_single,BA_single,gram_smul_right,gram_single,gram_single]
 by_cases E:up p t=s
 · subst s
   rw [dn_up]
   simp only [if_pos rfl,up_read,bw_up,Nat.cast_add,Nat.cast_one,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,ite_true,Nat.cast_one]
   ring
 · rw [if_neg E]
   by_cases h:s p=0
   · simp [h]
   · have J:t≠dn p s:=by
      intro A
      apply E
      rw [A,up_dn p s (Nat.pos_of_ne_zero h)]
     simp [J]
theorem FCraw_adjoint{K L N:ℕ}(p:Odd L N):
 Adj (FCraw (B:=K) p) ((DerivativeFermion.mjWeight p:ℂ) • FAraw p):=by
 apply adj_extend
 intro t s x y
 rw [FCraw_single,LinearMap.smul_apply,FAraw_single,gram_smul_right,gram_single,gram_single]
 have E:=DerivativeFermion.C_Adj p x y
 rw [LinearMap.smul_apply,DerivativeFermion.gram_smul_right] at E
 rw [E]
 split <;> ring
theorem Adj_symm{K L N:ℕ}{A B:Op K L N}(h:Adj A B):Adj B A:=by
 intro u v
 simpa only [gram_hermitian] using (congrArg star (h v u)).symm
lemma gram_sub_right{K L N:ℕ}(u v w:Mix K L N):gram u (v-w)=gram u v-gram u w:=by
 change gramRight u (v-w)=_
 rw [map_sub];rfl
lemma gram_sub_left{K L N:ℕ}(u v w:Mix K L N):gram (u-v) w=gram u w-gram v w:=by
 simpa only [starRingEnd_apply,gram_hermitian,map_sub] using
  congrArg (starRingEnd ℂ) (gram_sub_right w u v)
theorem Adj_sub{K L N:ℕ}{A B C D:Op K L N}(h:Adj A B)(k:Adj C D):Adj (A-C) (B-D):=by
 intro u v
 simp only [LinearMap.sub_apply,gram_sub_left,gram_sub_right,h u v,k u v]
theorem Adj_mul{K L N:ℕ}{A B C D:Op K L N}(h:Adj A B)(k:Adj C D):Adj (A*C) (D*B):=by
 intro u v
 change gram (A (C u)) v=gram u (D (B v))
 rw [h,k]
lemma gram_sum_left{K L N:ℕ}{ι:Type*}(s:Finset ι)(f:ι→Mix K L N)(v:Mix K L N):
 gram (∑i∈s,f i) v=∑i∈s,gram (f i) v:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi hs=>rw [Finset.sum_insert hi,gram_add_left,hs,Finset.sum_insert hi]
lemma gram_sum_right{K L N:ℕ}{ι:Type*}(s:Finset ι)(f:ι→Mix K L N)(v:Mix K L N):
 gram v (∑i∈s,f i)=∑i∈s,gram v (f i):=by
 change gramRight v (∑i∈s,f i)=_
 rw [map_sum];rfl
theorem Adj_sum{K L N:ℕ}{ι:Type*}(s:Finset ι)(A B:ι→Op K L N)(h:∀i∈s,Adj (A i) (B i)):
 Adj (∑i∈s,A i) (∑i∈s,B i):=by
 intro u v
 simp only [LinearMap.sum_apply,gram_sum_left,gram_sum_right]
 exact Finset.sum_congr rfl (fun i hi=>h i hi u v)
#print axioms BC_adjoint
#print axioms FCraw_adjoint
end AdS5CFT4.SUSY.FullMixed
