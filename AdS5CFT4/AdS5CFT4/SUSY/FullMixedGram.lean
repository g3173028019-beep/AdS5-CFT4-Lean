import AdS5CFT4.SUSY.FullMixedFock
/-! Actual positive mixed finite-rank Bargmann Gram for arbitrary marked
even/odd packets. The exterior Gram is the one with independently measured
arbitrary positive derivative weights, reused rather than re-enumerated. -/
noncomputable section
open BigOperators Finset
namespace AdS5CFT4.SUSY.FullMixed
def bw{K N:ℕ}(t:Occ K N):ℝ:=∏i:Color K N,((t i).factorial:ℝ)
lemma bw_pos{K N:ℕ}(t:Occ K N):0<bw t:=by
 unfold bw;exact Finset.prod_pos (fun i _=>by positivity)
theorem bw_up{K N:ℕ}(p:Color K N)(t:Occ K N):bw (up p t)=((t p:ℝ)+1)*bw t:=by
 unfold bw
 rw [Fintype.prod_eq_mul_prod_compl p,Fintype.prod_eq_mul_prod_compl p]
 have A:(∏i∈({p}ᶜ:Finset (Color K N)),(((up p t) i).factorial:ℝ))=
   ∏i∈({p}ᶜ:Finset (Color K N)),((t i).factorial:ℝ):=by
   apply Finset.prod_congr rfl
   intro i hi
   have E:p≠i:=by simpa [eq_comm] using hi
   rw [up_read,if_neg E,add_zero]
 rw [A,up_read]
 simp only [ite_true,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
 ring
def gram{K L N:ℕ}(u v:Mix K L N):ℂ:=
  ∑t∈u.support,(bw t:ℂ)*DerivativeFermion.gram (u t) (v t)
lemma gram_expand{K L N:ℕ}(u v:Mix K L N)(s:Finset (Occ K N))(hu:u.support⊆s):
 gram u v=∑t∈s,(bw t:ℂ)*DerivativeFermion.gram (u t) (v t):=by
 unfold gram
 apply Finset.sum_subset hu
 intro t _ ht
 rw [Finsupp.notMem_support_iff.mp ht,DerivativeFermion.gram_zero_left,mul_zero]
theorem gram_hermitian{K L N:ℕ}(u v:Mix K L N):star (gram u v)=gram v u:=by
 let s:=u.support∪v.support
 rw [gram_expand u v s Finset.subset_union_left,gram_expand v u s Finset.subset_union_right]
 change (starRingEnd ℂ) (∑t∈s,_) = _
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro t _
 rw [map_mul]
 change star ((bw t:ℂ))*star (DerivativeFermion.gram (u t) (v t))=_
 rw [DerivativeFermion.gram_hermitian]
 have A:star ((bw t:ℂ))=(bw t:ℂ):=Complex.conj_ofReal _
 rw [A]
lemma gram_add_right{K L N:ℕ}(u v w:Mix K L N):gram u (v+w)=gram u v+gram u w:=by
 unfold gram
 simp [Finsupp.add_apply,DerivativeFermion.gram_add_right,mul_add,Finset.sum_add_distrib]
lemma gram_smul_right{K L N:ℕ}(z:ℂ)(u v:Mix K L N):gram u (z • v)=z*gram u v:=by
 unfold gram
 simp only [Finsupp.smul_apply,DerivativeFermion.gram_smul_right,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro t _
 ring
lemma gram_add_left{K L N:ℕ}(u v w:Mix K L N):gram (u+v) w=gram u w+gram v w:=by
 have E:=congrArg (starRingEnd ℂ) (gram_add_right w u v)
 simpa only [starRingEnd_apply,gram_hermitian,map_add] using E
lemma gram_smul_left{K L N:ℕ}(z:ℂ)(u v:Mix K L N):gram (z • u) v=star z*gram u v:=by
 have E:=congrArg (starRingEnd ℂ) (gram_smul_right z v u)
 simpa only [starRingEnd_apply,gram_hermitian,map_mul] using E
@[simp] lemma gram_zero_left{K L N:ℕ}(v:Mix K L N):gram 0 v=0:=by simp [gram]
@[simp] lemma gram_zero_right{K L N:ℕ}(v:Mix K L N):gram v 0=0:=by simp [gram]
def gramRight{K L N:ℕ}(u:Mix K L N):Mix K L N→ₗ[ℂ]ℂ where
 toFun:=gram u
 map_add':=gram_add_right u
 map_smul' z v:=by rw [gram_smul_right];rfl
theorem gram_single{K L N:ℕ}(t s:Occ K N)(x y:F L N):
 gram (Finsupp.single t x) (Finsupp.single s y)=
  if t=s then (bw t:ℂ)*DerivativeFermion.gram x y else 0:=by
 by_cases E:x=0
 · subst x;simp
 unfold gram
 rw [Finsupp.support_single t E,Finset.sum_singleton,Finsupp.single_eq_same]
 by_cases H:t=s <;>simp [H,eq_comm]
theorem gram_self{K L N:ℕ}(u:Mix K L N):(gram u u).re=∑t∈u.support,bw t*(DerivativeFermion.gram (u t) (u t)).re:=by
 unfold gram
 rw [Complex.re_sum]
 apply Finset.sum_congr rfl
 intro t _
 simp [Complex.mul_re]
theorem gram_nonneg{K L N:ℕ}(u:Mix K L N):0≤(gram u u).re:=by
 rw [gram_self]
 exact Finset.sum_nonneg (fun t _=>mul_nonneg (bw_pos t).le (DerivativeFermion.gram_nonneg _))
theorem gram_positive{K L N:ℕ}(u:Mix K L N)(h:u≠0):0<(gram u u).re:=by
 rw [gram_self]
 obtain ⟨t,ht⟩:u.support.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (by simpa [Finsupp.support_eq_empty] using h)
 have hx:u t≠0:=Finsupp.mem_support_iff.mp ht
 exact lt_of_lt_of_le (mul_pos (bw_pos t) (DerivativeFermion.gram_positive _ hx))
  (Finset.single_le_sum (f:=fun s=>bw s*(DerivativeFermion.gram (u s) (u s)).re)
   (fun s _=>mul_nonneg (bw_pos s).le (DerivativeFermion.gram_nonneg _)) ht)
def Adj{K L N:ℕ}(A B:Op K L N):Prop:=∀u v,gram (A u) v=gram u (B v)
theorem adj_extend{K L N:ℕ}(A B:Op K L N)
 (h:∀t s:Occ K N,∀x y:F L N,gram (A (Finsupp.single t x)) (Finsupp.single s y)=
  gram (Finsupp.single t x) (B (Finsupp.single s y))):Adj A B:=by
 have H(t:Occ K N)(x:F L N):gramRight (A (Finsupp.single t x))=(gramRight (Finsupp.single t x)).comp B:=by
  apply Finsupp.lhom_ext
  intro s y
  exact h t s x y
 intro u v
 have E:(gramRight v).comp A=gramRight (B v):=by
  apply Finsupp.lhom_ext
  intro t x
  have J:=LinearMap.congr_fun (H t x) v
  change gram (A (Finsupp.single t x)) v=gram (Finsupp.single t x) (B v) at J
  change gram v (A (Finsupp.single t x))=gram (B v) (Finsupp.single t x)
  simpa only [gram_hermitian] using congrArg star J
 have J:=LinearMap.congr_fun E u
 change gram v (A u)=gram (B v) u at J
 simpa only [gram_hermitian] using congrArg star J
#print axioms bw_up
#print axioms gram_positive
#print axioms adj_extend
end AdS5CFT4.SUSY.FullMixed
