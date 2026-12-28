import AdS5CFT4.SUSY.DerivativeFermionExterior
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
/-! Actual finite-color derivative-mode exterior occupation basis
over any finite K,N. Generalize previous actual four-R-mode
construction to independent color-and-derivative indices.
The sign of left contraction is measured from multiplication
and CAR, not separately assigned. -/
noncomputable section
open Finset Set Set.powersetCard
namespace AdS5CFT4.SUSY.DerivativeFermion
abbrev Ix(K N:ℕ):=Fin (Fintype.card (Mode K N))
def ixEquiv(K N:ℕ):Mode K N≃Ix K N:=Fintype.equivFin _
def vbasis(K N:ℕ):Module.Basis (Ix K N) ℂ (Vec K N):=
 (Pi.basisFun ℂ (Mode K N)).reindex (ixEquiv K N)
def ebasis(K N:ℕ):Module.Basis (Finset (Ix K N)) ℂ (Fock K N):=(vbasis K N).ExteriorAlgebra
lemma vbasis_read(K N:ℕ)(i:Ix K N):vbasis K N i=basis ((ixEquiv K N).symm i):=by
 ext j
 simp [vbasis,basis,Pi.basisFun_apply,Pi.single_apply]
lemma exterior_single {K N:ℕ}(i:Ix K N):
 ebasis K N {i}=χ ((ixEquiv K N).symm i):=by
 let s:Set.powersetCard (Ix K N) 1:=⟨{i},by simp⟩
 have hm:ofFinEmbEquiv.symm s (0:Fin 1)∈s:=
  (mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨0,rfl⟩
 have H:ofFinEmbEquiv.symm s (0:Fin 1)=i:=Finset.mem_singleton.mp hm
 change ebasis K N s=_
 unfold ebasis
 rw [ExteriorAlgebra.basis_apply_powersetCard]
 change ExteriorAlgebra.ιMulti ℂ 1 ((vbasis K N) ∘ ofFinEmbEquiv.symm s)=_
 rw [ExteriorAlgebra.ιMulti_succ_apply]
 simp [H,vbasis_read,χ]
lemma A_multi_absent {K N:ℕ}(p:Mode K N)(n:ℕ)(v:Fin n→Vec K N)
 (h:∀i,v i p=0):A p (ExteriorAlgebra.ιMulti ℂ n v)=0:=by
 induction n with
 | zero=>simp [A_vac]
 | succ n ih=>
   rw [ExteriorAlgebra.ιMulti_succ_apply]
   change CliffordAlgebra.contractLeft _ (ExteriorAlgebra.ι ℂ (v 0)*ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v))=0
   rw [CliffordAlgebra.contractLeft_ι_mul]
   have T:A p (ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v))=0:=ih _ (fun i=>h i.succ)
   change v 0 p • _-ExteriorAlgebra.ι ℂ (v 0)*A p _=0
   rw [h,T,zero_smul,mul_zero,sub_zero]
theorem A_basis_absent {K N:ℕ}(i:Ix K N)(s:Finset (Ix K N))(h:i∉s):
 A ((ixEquiv K N).symm i) (ebasis K N s)=0:=by
 unfold ebasis
 rw [ExteriorAlgebra.basis_apply]
 apply A_multi_absent
 intro q
 let p:Set.powersetCard (Ix K N) s.card:=(prodEquiv.symm s).2
 let j:=ofFinEmbEquiv.symm p q
 have hm:j∈p:=(mem_range_ofFinEmbEquiv_symm_iff_mem p j).mp ⟨q,rfl⟩
 have H:j≠i:=by intro J;apply h;subst i;exact hm
 change vbasis K N j ((ixEquiv K N).symm i)=0
 rw [vbasis_read,basis]
 simp [Pi.single_apply,H,Ne.symm H]
theorem C_basis_present {K N:ℕ}(i:Ix K N)(s:Finset (Ix K N))(h:i∈s):
 χ ((ixEquiv K N).symm i)*ebasis K N s=0:=by
 let p:Set.powersetCard (Ix K N) 1:=⟨{i},by simp⟩
 let q:Set.powersetCard (Ix K N) s.card:=⟨s,rfl⟩
 have H:¬Disjoint p.val q.val:=by simp [p,q,h]
 have T:=ExteriorAlgebra.basis_mul_of_not_disjoint (vbasis K N) p q H
 change ebasis K N {i}*ebasis K N s=0 at T
 rw [exterior_single] at T
 exact T
theorem C_basis_absent {K N:ℕ}(i:Ix K N)(s:Finset (Ix K N))(h:i∉s):
 ∃ε:ℂ,(ε=1∨ε= -1)∧χ ((ixEquiv K N).symm i)*ebasis K N s=ε • ebasis K N (Insert.insert i s):=by
 let p:Set.powersetCard (Ix K N) 1:=⟨{i},by simp⟩
 let q:Set.powersetCard (Ix K N) s.card:=⟨s,rfl⟩
 have H:Disjoint p.val q.val:=by simp [p,q,h]
 have T:=ExteriorAlgebra.basis_mul_of_disjoint (vbasis K N) p q H
 let ε:ℤˣ:=(permOfDisjoint H).sign
 have U:(disjUnion H).val=Insert.insert i s:=by
  change p.val.disjUnion q.val H=_
  simp [p,q,Finset.disjUnion_eq_union]
 change ebasis K N {i}*ebasis K N s=ε • ebasis K N (disjUnion H).val at T
 rw [U,exterior_single] at T
 obtain he|he:=Int.units_eq_one_or ε
 · exact ⟨1,Or.inl rfl,by simpa [he] using T⟩
 · exact ⟨-1,Or.inr rfl,by simpa [he] using T⟩
theorem A_measured_sign {K N:ℕ}(i:Ix K N)(s:Finset (Ix K N))(h:i∉s)
 (ε:ℂ)(he:ε=1∨ε= -1)
 (H:χ ((ixEquiv K N).symm i)*ebasis K N s=ε • ebasis K N (Insert.insert i s)):
 A ((ixEquiv K N).symm i) (ebasis K N (Insert.insert i s))=ε • ebasis K N s:=by
 have T:=car_mul ((ixEquiv K N).symm i) ((ixEquiv K N).symm i) (ebasis K N s)
 rw [A_basis_absent i s h,mul_zero,sub_zero,δ,if_pos rfl,one_smul,H,map_smul] at T
 rcases he with rfl|rfl
 · simpa using T
 · simp at T ⊢
   simpa only [neg_neg] using congrArg (fun v:Fock K N=> -v) T
#print axioms exterior_single
#print axioms A_basis_absent
#print axioms C_basis_absent
#print axioms A_measured_sign
end AdS5CFT4.SUSY.DerivativeFermion
