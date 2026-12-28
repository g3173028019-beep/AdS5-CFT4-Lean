import AdS5CFT4.SUSY.CompactMixedGram
import AdS5CFT4.SUSY.DerivativeFermionDynamicAdjoint
/-! True mixed boson-fermion radial adjoints in the same
factorial/exterior Gram, not an artificial trace basis. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
theorem BC_adjoint{N:ℕ}(p:Color N):Adj (BC p) (BA p):=by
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
theorem FC_adjoint{N:ℕ}(p:Color N):Adj (FC p) (FA p):=by
 apply adj_extend
 intro t s x y
 rw [FC_single,FA_single,gram_single,gram_single]
 have E:=DerivativeFermion.C_Adj (mode p)
 have H:DerivativeFermion.mjWeight (mode p)=1:=by
  simp [DerivativeFermion.mjWeight,mode,DerivativeFermion.radialWeight]
 rw [H,Complex.ofReal_one,one_smul] at E
 rw [E]
theorem Adj_symm{N:ℕ}{A B:Op N}(h:Adj A B):Adj B A:=by
 intro u v
 simpa only [gram_hermitian] using (congrArg star (h v u)).symm
lemma gram_sub_right{N:ℕ}(u v w:Mix N):gram u (v-w)=gram u v-gram u w:=by
 change gramRight u (v-w)=_
 rw [map_sub];rfl
lemma gram_sub_left{N:ℕ}(u v w:Mix N):gram (u-v) w=gram u w-gram v w:=by
 simpa only [starRingEnd_apply,gram_hermitian,map_sub] using
  congrArg (starRingEnd ℂ) (gram_sub_right w u v)
theorem Adj_sub{N:ℕ}{A B C D:Op N}(h:Adj A B)(k:Adj C D):Adj (A-C) (B-D):=by
 intro u v
 simp only [LinearMap.sub_apply,gram_sub_left,gram_sub_right,h u v,k u v]
theorem Adj_mul{N:ℕ}{A B C D:Op N}(h:Adj A B)(k:Adj C D):Adj (A*C) (D*B):=by
 intro u v
 change gram (A (C u)) v=gram u (D (B v))
 rw [h,k]
lemma gram_sum_left{N:ℕ}{ι:Type*}(s:Finset ι)(f:ι→Mix N)(v:Mix N):
 gram (∑i∈s,f i) v=∑i∈s,gram (f i) v:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi hs=>rw [Finset.sum_insert hi,gram_add_left,hs,Finset.sum_insert hi]
lemma gram_sum_right{N:ℕ}{ι:Type*}(s:Finset ι)(f:ι→Mix N)(v:Mix N):
 gram v (∑i∈s,f i)=∑i∈s,gram v (f i):=by
 change gramRight v (∑i∈s,f i)=_
 rw [map_sum];rfl
theorem Adj_sum{N:ℕ}{ι:Type*}(s:Finset ι)(A B:ι→Op N)(h:∀i∈s,Adj (A i) (B i)):
 Adj (∑i∈s,A i) (∑i∈s,B i):=by
 intro u v
 simp only [LinearMap.sum_apply,gram_sum_left,gram_sum_right]
 exact Finset.sum_congr rfl (fun i hi=>h i hi u v)
#print axioms BC_adjoint
#print axioms FC_adjoint
end AdS5CFT4.SUSY.CompactMixed
