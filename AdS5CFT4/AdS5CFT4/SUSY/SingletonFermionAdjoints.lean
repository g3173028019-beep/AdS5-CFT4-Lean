import AdS5CFT4.SUSY.SingletonFermionBasis
import AdS5CFT4.SUSY.SingletonGramAdjoint

/-! Full fermionic Bargmann adjoint check from the measured
actual exterior permutation sign. Inserting a missing label
and contracting it back use the SAME real sign. This sign is
not redefined independently for annihilation. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
open scoped TensorProduct

def fermSign(a:Fin 4)(s:Finset (Fin 4)):ℂ:=
 if h:a∈s then 0 else Classical.choose (wedge_basis_absent a s h)

theorem fermSign_present(a:Fin 4)(s:Finset (Fin 4))(h:a∈s):fermSign a s=0:=by
 simp [fermSign,h]

theorem fermSign_absent(a:Fin 4)(s:Finset (Fin 4))(h:a∉s):
 (fermSign a s=1∨fermSign a s= -1)∧
 wedge (rBasis a) (oneParticleBasis s)=fermSign a s • oneParticleBasis (Insert.insert a s):=by
 unfold fermSign
 rw [dif_neg h]
 exact Classical.choose_spec (wedge_basis_absent a s h)

lemma fermSign_real(a:Fin 4)(s:Finset (Fin 4)):star (fermSign a s)=fermSign a s:=by
 by_cases h:a∈s
 · rw [fermSign_present a s h,star_zero]
 · rcases (fermSign_absent a s h).1 with e|e <;>rw [e] <;>simp

theorem fCreate_basis(a:Fin 4)(m:BI→₀ℕ)(s:Finset (Fin 4)):
 fCreate a (basis (m,s))=fermSign a s • basis (m,Insert.insert a s):=by
 rw [basis_read,fCreate_tmul,basis_read]
 by_cases h:a∈s
 · rw [fermSign_present a s h,wedge_basis_present a s h,TensorProduct.tmul_zero,zero_smul]
 · rw [(fermSign_absent a s h).2,TensorProduct.tmul_smul]

theorem fAnnih_basis_absent(a:Fin 4)(m:BI→₀ℕ)(s:Finset (Fin 4))(h:a∉s):
 fAnnih a (basis (m,s))=0:=by
 rw [basis_read,fAnnih_tmul,insert_basis_absent a s h,TensorProduct.tmul_zero]

theorem fAnnih_basis_present(a:Fin 4)(m:BI→₀ℕ)(t:Finset (Fin 4))(h:a∈t):
 fAnnih a (basis (m,t))=fermSign a (t.erase a) • basis (m,t.erase a):=by
 let s:=t.erase a
 have ha:a∉s:=notMem_erase a t
 obtain ⟨Hε,T⟩:=fermSign_absent a s ha
 have I:=insert_measured_sign a s ha (fermSign a s) Hε T
 have E:Insert.insert a s=t:=insert_erase h
 rw [E] at I
 rw [basis_read,fAnnih_tmul,basis_read,I,TensorProduct.tmul_smul]

theorem fermion_adjoint(a:Fin 4):Adj (fCreate a) (fAnnih a):=by
 apply adjoint_extend
 rintro ⟨m,s⟩ ⟨n,t⟩
 rw [fCreate_basis,gram_smul_left,fermSign_real,gram_basis]
 by_cases hs:a∈s
 · rw [fermSign_present a s hs,zero_mul]
   by_cases ht:a∈t
   · rw [fAnnih_basis_present a n t ht,gram_smul_right,gram_basis]
     have H:(m,s)≠(n,t.erase a):=by
      intro h
      have K:s=t.erase a:=congrArg Prod.snd h
      rw [K] at hs
      exact notMem_erase _ _ hs
     rw [if_neg H,mul_zero]
   · rw [fAnnih_basis_absent a n t ht]
     simp [gram]
 · by_cases ht:a∈t
   · rw [fAnnih_basis_present a n t ht,gram_smul_right,gram_basis]
     have H: (m,Insert.insert a s)=(n,t) ↔ (m,s)=(n,t.erase a):=by
      constructor
      · intro h
        have hm:=congrArg Prod.fst h
        have ht':Insert.insert a s=t:=congrArg Prod.snd h
        have hse:s=t.erase a:=by rw [←ht',erase_insert hs]
        exact Prod.ext hm hse
      · intro h
        have hm:=congrArg Prod.fst h
        have hse:s=t.erase a:=congrArg Prod.snd h
        exact Prod.ext hm (by rw [hse,insert_erase ht])
     by_cases h:(m,s)=(n,t.erase a)
     · rw [if_pos (H.mpr h),if_pos h]
       have E:s=t.erase a:=congrArg Prod.snd h
       rw [←E]
       rfl
     · rw [if_neg (H.not.mpr h),if_neg h,mul_zero,mul_zero]
   · rw [fAnnih_basis_absent a n t ht]
     have H:(m,Insert.insert a s)≠(n,t):=by
      intro h
      have E:Insert.insert a s=t:=congrArg Prod.snd h
      apply ht
      rw [←E]
      exact mem_insert_self _ _
     rw [if_neg H,mul_zero]
     simp [gram]

#print axioms fCreate_basis
#print axioms fAnnih_basis_present
#print axioms fermion_adjoint
end AdS5CFT4.SUSY.Singleton
