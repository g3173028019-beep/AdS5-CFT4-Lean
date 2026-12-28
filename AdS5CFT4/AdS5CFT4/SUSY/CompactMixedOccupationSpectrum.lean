import AdS5CFT4.SUSY.CompactMixedPhysicalParity
/-! The literal finite-color mixed number operator really measures
the independent scalar occupations plus the exterior subset size,
not a trace-word inferred degree. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
open AdS5CFT4.SUSY.DerivativeFermion
set_option backward.isDefEq.respectTransparency false

def modeEquiv(N:ℕ):Color N≃Mode 1 N where
  toFun:=mode
  invFun q:=q.2
  left_inv p:=rfl
  right_inv q:=by
    rcases q with ⟨a,i,j⟩
    have E:a=0:=Subsingleton.elim _ _
    subst a;rfl
lemma ext_Num_term{N:ℕ}(i:Ix 1 N)(s:Finset (Ix 1 N)):
    C ((ixEquiv 1 N).symm i) (A ((ixEquiv 1 N).symm i) (ebasis 1 N s))=
      if i∈s then ebasis 1 N s else 0:=by
  by_cases h:i∈s
  · rw [if_pos h,A_basis_present i s h,map_smul,C_basis_read,Finset.insert_erase h,smul_smul]
    rcases (sign_absent i (s.erase i) (Finset.notMem_erase i s)).1 with E|E <;>rw [E] <;>norm_num
  · rw [if_neg h,A_basis_absent i s h,map_zero]
lemma ext_Num_basis{N:ℕ}(s:Finset (Ix 1 N)):
    (∑p:Color N,C (mode p) (A (mode p) (ebasis 1 N s)))=(s.card:ℂ) • ebasis 1 N s:=by
  let E:Color N≃Ix 1 N:=(modeEquiv N).trans (ixEquiv 1 N)
  calc
    _=∑i:Ix 1 N,C ((ixEquiv 1 N).symm i) (A ((ixEquiv 1 N).symm i) (ebasis 1 N s)):=by
      apply Fintype.sum_equiv E
      intro p
      have H:(ixEquiv 1 N).symm (E p)=mode p:=by simp [E,modeEquiv]
      rw [H]
    _=_:=by
      simp only [ext_Num_term,←Finset.sum_filter]
      simp [Nat.cast_smul_eq_nsmul]

lemma NF_occ_basis{N:ℕ}(t:Occ N)(s:Finset (Ix 1 N)):
    NF N (Finsupp.single t (ebasis 1 N s))=(s.card:ℂ) • Finsupp.single t (ebasis 1 N s):=by
  rw [NF_on_single,ext_Num_basis,Finsupp.smul_single]
theorem actual_length_occ_basis{N:ℕ}(t:Occ N)(s:Finset (Ix 1 N)):
    flavorLength N (Finsupp.single t (ebasis 1 N s))=
      ((occCount t+s.card:ℕ):ℂ) • Finsupp.single t (ebasis 1 N s):=by
  simp only [flavorLength,LinearMap.add_apply,NB_on_single,NF_occ_basis,Nat.cast_add,add_smul]

def mixCoord{N:ℕ}(t:Occ N)(s:Finset (Ix 1 N)):Mix N→ₗ[ℂ]ℂ:=
  ((ebasis 1 N).coord s).comp (Finsupp.lapply t)
lemma mixCoord_basis{N:ℕ}(t u:Occ N)(s r:Finset (Ix 1 N)):
    mixCoord t s (Finsupp.single u (ebasis 1 N r))=if t=u∧s=r then 1 else 0:=by
  change (ebasis 1 N).repr ((Finsupp.single u (ebasis 1 N r)) t) s=_
  by_cases E:t=u
  · subst u;simp [Finsupp.single_eq_same,eq_comm,Module.Basis.repr_self,Finsupp.single_apply]
  · simp [Finsupp.single_eq_of_ne E,E]

theorem actual_length_coord{N:ℕ}(v:Mix N)(t:Occ N)(s:Finset (Ix 1 N)):
    mixCoord t s (flavorLength N v)=((occCount t+s.card:ℕ):ℂ)*mixCoord t s v:=by
  have E:(mixCoord t s).comp (flavorLength N)=((occCount t+s.card:ℕ):ℂ) • mixCoord t s:=by
    apply Finsupp.lhom_ext
    intro u
    have H:((mixCoord t s).comp (flavorLength N)).comp (Finsupp.lsingle u)=
        (((occCount t+s.card:ℕ):ℂ) • mixCoord t s).comp (Finsupp.lsingle u):=by
      apply (ebasis 1 N).ext
      intro r
      change mixCoord t s (flavorLength N (Finsupp.single u (ebasis 1 N r)))=
        ((occCount t+s.card:ℕ):ℂ)*mixCoord t s (Finsupp.single u (ebasis 1 N r))
      rw [actual_length_occ_basis,map_smul,smul_eq_mul,mixCoord_basis]
      by_cases H:t=u∧s=r
      · rcases H with ⟨rfl,rfl⟩;simp
      · simp [H]
    intro b
    exact LinearMap.congr_fun H b
  exact LinearMap.congr_fun E v

#print axioms NF_occ_basis
#print axioms actual_length_occ_basis
#print axioms actual_length_coord
end AdS5CFT4.SUSY.CompactMixed
