import AdS5CFT4.SUSY.DerivativeFermionWeightedGram
/-! Genuine radial adjoint of each color/derivative creation
and contraction on the full finite exterior algebra.
C_p† = w_p A_p, A_p† = w_p^{-1} C_p, where w_p is
the measured singleton derivative norm. -/
noncomputable section
open Finset BigOperators
namespace AdS5CFT4.SUSY.DerivativeFermion
def C {K N:ℕ}(p:Mode K N):Op K N:=LinearMap.mulLeft ℂ (χ p)
def sign {K N:ℕ}(i:Ix K N)(s:Finset (Ix K N)):ℂ:=
 if h:i∈s then 0 else Classical.choose (C_basis_absent i s h)
lemma sign_present {K N:ℕ}(i:Ix K N)(s:Finset (Ix K N))(h:i∈s):sign i s=0:=by simp [sign,h]
lemma sign_absent {K N:ℕ}(i:Ix K N)(s:Finset (Ix K N))(h:i∉s):
 (sign i s=1∨sign i s= -1)∧χ ((ixEquiv K N).symm i)*ebasis K N s=sign i s • ebasis K N (Insert.insert i s):=by
 unfold sign
 rw [dif_neg h]
 exact Classical.choose_spec (C_basis_absent i s h)
lemma sign_real {K N:ℕ}(i:Ix K N)(s:Finset (Ix K N)):star (sign i s)=sign i s:=by
 by_cases h:i∈s
 · rw [sign_present i s h,star_zero]
 · rcases (sign_absent i s h).1 with e|e <;>rw [e] <;>simp
lemma C_basis_read {K N:ℕ}(i:Ix K N)(s:Finset (Ix K N)):
 C ((ixEquiv K N).symm i) (ebasis K N s)=sign i s • ebasis K N (Insert.insert i s):=by
 change χ ((ixEquiv K N).symm i)*ebasis K N s=_
 by_cases h:i∈s
 · rw [C_basis_present i s h,sign_present i s h,zero_smul]
 · exact (sign_absent i s h).2
lemma A_basis_present {K N:ℕ}(i:Ix K N)(t:Finset (Ix K N))(h:i∈t):
 A ((ixEquiv K N).symm i) (ebasis K N t)=sign i (t.erase i) • ebasis K N (t.erase i):=by
 have H:=sign_absent i (t.erase i) (notMem_erase i t)
 have E:=A_measured_sign i (t.erase i) (notMem_erase i t) _ H.1 H.2
 simpa only [insert_erase h] using E

theorem creation_adjoint{K N:ℕ}(i:Ix K N):
 Adj (C ((ixEquiv K N).symm i)) ((weight i:ℂ) • A ((ixEquiv K N).symm i)):=by
 apply adjoint_extend
 intro s t
 rw [C_basis_read,gram_smul_left,sign_real,gram_basis,LinearMap.smul_apply,gram_smul_right]
 by_cases hs:i∈s
 · rw [sign_present i s hs,zero_mul]
   by_cases ht:i∈t
   · rw [A_basis_present i t ht,gram_smul_right,gram_basis]
     have E:s≠t.erase i:=by intro h;rw [h] at hs;exact notMem_erase _ _ hs
     simp [E]
   · rw [A_basis_absent i t ht,gram_zero_right,mul_zero]
 · by_cases ht:i∈t
   · rw [A_basis_present i t ht,gram_smul_right,gram_basis]
     have E:Insert.insert i s=t ↔ s=t.erase i:=by
      constructor
      · intro h;rw [←h,erase_insert hs]
      · intro h;rw [h,insert_erase ht]
     by_cases h:s=t.erase i
     · rw [if_pos (E.mpr h),if_pos h,←h,weight_insert i s hs]
       push_cast;ring
     · rw [if_neg (E.not.mpr h),if_neg h,mul_zero,mul_zero,mul_zero]
   · rw [A_basis_absent i t ht,gram_zero_right,mul_zero]
     have E:Insert.insert i s≠t:=by intro h;apply ht;rw [←h];exact mem_insert_self _ _
     rw [if_neg E,mul_zero]

lemma Adj_symm{K N:ℕ}{A B:Op K N}(h:Adj A B):Adj B A:=by
 intro u v
 have E:=congrArg star (h v u)
 simpa only [gram_hermitian] using E.symm
lemma Adj_mul{K N:ℕ}{A B A' B':Op K N}(h:Adj A A')(k:Adj B B'):Adj (A*B) (B'*A'):=by
 intro u v
 simp only [Module.End.mul_apply]
 rw [h (B u) v,k u (A' v)]
lemma Adj_smul{K N:ℕ}{A B:Op K N}(h:Adj A B)(z:ℂ):Adj (z • A) (star z • B):=by
 intro u v
 simp only [LinearMap.smul_apply,gram_smul_left,gram_smul_right]
 rw [h u v]
lemma Adj_sum{K N:ℕ}{I:Type*}(s:Finset I)(A B:I→Op K N)(h:∀i∈s,Adj (A i) (B i)):
 Adj (∑i∈s,A i) (∑i∈s,B i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>intro u v;simp
 | insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    intro u v
    have E:=h i (Finset.mem_insert_self _ _) u v
    have F:=ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)) u v
    simp only [LinearMap.add_apply,gram_add_left,gram_add_right,E,F]
theorem annihilation_adjoint{K N:ℕ}(i:Ix K N):
 Adj (A ((ixEquiv K N).symm i)) (((weight i:ℂ)⁻¹) • C ((ixEquiv K N).symm i)):=by
 have h:=Adj_smul (Adj_symm (creation_adjoint i)) ((weight i:ℂ)⁻¹)
 have E:(weight i:ℂ)≠0:=by exact_mod_cast (weight_pos i).ne'
 simpa [smul_smul,inv_mul_cancel₀ E,Complex.star_def] using h
#print axioms creation_adjoint
#print axioms annihilation_adjoint
#print axioms Adj_mul
#print axioms Adj_sum
end AdS5CFT4.SUSY.DerivativeFermion
