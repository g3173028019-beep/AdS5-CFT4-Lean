import AdS5CFT4.SUSY.SingletonScalarExtract

/-! Actual algebraic irreducibility of the physical singleton
under the displayed physical superconformal generators.
Positivity/adjoints give a scalar overlap, the genuine diagonal
operators extract one scalar basis vector, and actual SU(4)
root exchanges connect all six. Raising cyclicity then gives
the whole physical module. No global group exponentiation or
interacting local-operator construction is asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

section ScalarWalk
variable (M:Submodule ℂ Fock)
variable (rstable:∀a b:Fin 4,∀v∈M,R a b v∈M)
include rstable

theorem scalar_walk (t:Finset (Fin 4))(ht:t.card=2):
 ∀d:ℕ,∀s:Finset (Fin 4),s.card=2→(t\s).card=d→
 basis (0,s)∈M→basis (0,t)∈M:=by
 intro d
 induction d using Nat.strong_induction_on with
 | ind d ih=>
   intro s hs hd hv
   by_cases he:s=t
   · simpa [he] using hv
   · have T:¬t⊆s:=by
      intro H;apply he;exact (eq_of_subset_of_card_le H (by omega)).symm
     have S:¬s⊆t:=by
      intro H;apply he;exact eq_of_subset_of_card_le H (by omega)
     obtain ⟨a,hat,ansa⟩:=Finset.not_subset.mp T
     obtain ⟨b,bs,bnt⟩:=Finset.not_subset.mp S
     let u:Finset (Fin 4):=Insert.insert a (s.erase b)
     have A:a∉s.erase b:=fun H=>ansa (mem_of_mem_erase H)
     have hu:u.card=2:=by
      unfold u;rw [card_insert_of_notMem A,card_erase_of_mem bs,hs]
     have mem:=rstable a b _ hv
     rw [R_swap a b _ _ ansa bs] at mem
     have Hu:basis (0,u)∈M:=(M.smul_mem_iff (R_swap_sign a b s ansa bs)).mp mem
     have E:t\u=(t\s).erase a:=by
      ext x
      by_cases x1:x=a
      · subst x;simp [u]
      · by_cases x2:x=b
        · subst x;simp [u,bnt]
        · simp [u,x1,x2]
     have Ma:a∈t\s:=mem_sdiff.mpr ⟨hat,ansa⟩
     have L:(t\u).card<d:=by
      rw [E,card_erase_of_mem Ma,←hd]
      have N:=card_pos.mpr ⟨a,Ma⟩
      omega
     exact ih _ L u hu rfl Hu

theorem all_scalar(s t:Finset (Fin 4))(hs:s.card=2)(ht:t.card=2)
 (h:basis (0,s)∈M):basis (0,t)∈M:=
 scalar_walk M rstable t ht _ s hs rfl h

end ScalarWalk

theorem actual_irreducible(M:Submodule ℂ Fock)(sub:M≤physicalSpace)
 (pstable:∀i j v,v∈M→P i j v∈M)
 (qstable:∀i a v,v∈M→Q i a v∈M)
 (qbstable:∀i a v,v∈M→Qbar i a v∈M)
 (kstable:∀i j v,v∈M→K i j v∈M)
 (sstable:∀i a v,v∈M→S i a v∈M)
 (sbstable:∀i a v,v∈M→Sbar i a v∈M)
 (dstable:∀v∈M,energy v∈M)
 (rstable:∀a b:Fin 4,∀v∈M,R a b v∈M):
 M=⊥∨M=physicalSpace:=by
 by_cases h:M=⊥
 · exact Or.inl h
 · right
   obtain ⟨w,hw,w0⟩:=M.ne_bot_iff.mp h
   obtain ⟨s,hs,v,hv,overlap⟩:=scalar_overlap M kstable sstable sbstable w hw w0 (sub hw)
   have stable(d:Diag)(v:Fock)(hv:v∈M):diagOp d v∈M:=by
    cases d with
    | none=>exact dstable v hv
    | some a=>exact rstable a a v hv
   have H:=scalar_extract M stable s hs v hv (sub hv) overlap
   have seeds(t:Finset (Fin 4))(ht:t.card=2):basis (0,t)∈M:=
    all_scalar M rstable s t hs ht H
   apply le_antisymm sub
   intro x hx
   exact every_physical M seeds pstable qstable qbstable x hx

#print axioms scalar_walk
#print axioms actual_irreducible
end AdS5CFT4.SUSY.Singleton
