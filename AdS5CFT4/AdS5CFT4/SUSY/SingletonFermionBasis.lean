import AdS5CFT4.SUSY.SingletonNumberBasis

/-! Fermionic creation and contraction on the actual exterior
basis, with the permutation sign furnished by Mathlib's
ordered exterior product. There is no substitute finite
Clifford matrix or postulated occupation action. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset Set Set.powersetCard

lemma exterior_singleton(a:Fin 4):
 oneParticleBasis {a}=ExteriorAlgebra.ι ℂ (rBasis a):=by
 let s:Set.powersetCard (Fin 4) 1:=⟨{a},by simp⟩
 have ha:ofFinEmbEquiv.symm s (0:Fin 1)∈s:=
  (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨0,rfl⟩
 have h:ofFinEmbEquiv.symm s (0:Fin 1)=a:=Finset.mem_singleton.mp ha
 change oneParticleBasis s=_
 unfold oneParticleBasis
 rw [ExteriorAlgebra.basis_apply_powersetCard]
 change ExteriorAlgebra.ιMulti ℂ 1 ((Pi.basisFun ℂ (Fin 4)) ∘ ofFinEmbEquiv.symm s)=_
 rw [ExteriorAlgebra.ιMulti_succ_apply]
 simp [h,rBasis]

lemma insert_multi_absent(a:Fin 4)(n:ℕ)(v:Fin n→RVector)
 (h:∀i,v i a=0):insert (rCovector a) (ExteriorAlgebra.ιMulti ℂ n v)=0:=by
 induction n with
 | zero=>simp [insert]
 | succ n ih=>
   rw [ExteriorAlgebra.ιMulti_succ_apply]
   change CliffordAlgebra.contractLeft (rCovector a)
      (ExteriorAlgebra.ι ℂ (v 0)*ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v))=0
   rw [CliffordAlgebra.contractLeft_ι_mul]
   have H:(rCovector a) (v 0)=0:=h 0
   have T:insert (rCovector a) (ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v))=0:=
    ih _ (fun i=>h i.succ)
   rw [H]
   change (0:ℂ) • _-ExteriorAlgebra.ι ℂ (v 0)*insert (rCovector a) _=_
   rw [T,zero_smul,mul_zero,sub_zero]

theorem insert_basis_absent(a:Fin 4)(s:Finset (Fin 4))(h:a∉s):
 insert (rCovector a) (oneParticleBasis s)=0:=by
 unfold oneParticleBasis
 rw [ExteriorAlgebra.basis_apply]
 apply insert_multi_absent
 intro i
 let p:Set.powersetCard (Fin 4) s.card:=(prodEquiv.symm s).2
 let j:=ofFinEmbEquiv.symm p i
 have mem:j∈p:=(mem_range_ofFinEmbEquiv_symm_iff_mem p j).mp ⟨i,rfl⟩
 have H:j≠a:=by intro J;apply h;subst a;exact mem
 change (Pi.basisFun ℂ (Fin 4) j) a=0
 simp [Pi.basisFun_apply,H,Ne.symm H]

theorem wedge_basis_present(a:Fin 4)(s:Finset (Fin 4))(h:a∈s):
 wedge (rBasis a) (oneParticleBasis s)=0:=by
 let p:Set.powersetCard (Fin 4) 1:=⟨{a},by simp⟩
 let q:Set.powersetCard (Fin 4) s.card:=⟨s,rfl⟩
 have H:¬Disjoint p.val q.val:=by
  simp [p,q,h]
 have T:=ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ (Fin 4)) p q H
 change oneParticleBasis {a}*oneParticleBasis s=0 at T
 rw [exterior_singleton] at T
 exact T

/-- A sign is measured by the actual finite permutation
needed to sort the enlarged exterior product. -/
theorem wedge_basis_absent(a:Fin 4)(s:Finset (Fin 4))(h:a∉s):
 ∃ε:ℂ,(ε=1∨ε= -1)∧
 wedge (rBasis a) (oneParticleBasis s)=ε • oneParticleBasis (Insert.insert a s):=by
 let p:Set.powersetCard (Fin 4) 1:=⟨{a},by simp⟩
 let q:Set.powersetCard (Fin 4) s.card:=⟨s,rfl⟩
 have H:Disjoint p.val q.val:=by simp [p,q,h]
 have T:=ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ (Fin 4)) p q H
 let ε:ℤˣ:=(permOfDisjoint H).sign
 have union:(disjUnion H).val=Insert.insert a s:=by
  change p.val.disjUnion q.val H=_
  simp [p,q,Finset.disjUnion_eq_union]
 change oneParticleBasis {a}*oneParticleBasis s=ε • oneParticleBasis (disjUnion H).val at T
 rw [union,exterior_singleton] at T
 obtain he|he:=Int.units_eq_one_or ε
 · refine ⟨1,Or.inl rfl,?_⟩
   rw [he] at T
   simpa [wedge] using T
 · refine ⟨-1,Or.inr rfl,?_⟩
   rw [he] at T
   simpa [wedge] using T

theorem insert_after_wedge(a:Fin 4)(s:Finset (Fin 4))(h:a∉s):
 insert (rCovector a) (wedge (rBasis a) (oneParticleBasis s))=oneParticleBasis s:=by
 have H:=wedge_insert (rBasis a) (rCovector a) (oneParticleBasis s)
 rw [insert_basis_absent a s h,rPairing,if_pos rfl,one_smul] at H
 simpa [wedge] using H

theorem insert_measured_sign(a:Fin 4)(s:Finset (Fin 4))(h:a∉s)
 (ε:ℂ)(he:ε=1∨ε= -1)
 (H:wedge (rBasis a) (oneParticleBasis s)=ε • oneParticleBasis (Insert.insert a s)):
 insert (rCovector a) (oneParticleBasis (Insert.insert a s))=ε • oneParticleBasis s:=by
 have T:=insert_after_wedge a s h
 rw [H,map_smul] at T
 rcases he with rfl|rfl
 · simpa using T
 · simp at T ⊢
   simpa only [neg_neg] using congrArg (fun v:Multiplet=> -v) T

#print axioms exterior_singleton
#print axioms insert_basis_absent
#print axioms wedge_basis_present
#print axioms wedge_basis_absent
#print axioms insert_measured_sign
end AdS5CFT4.SUSY.Singleton
