import AdS5CFT4.SUSY.SingletonIndexWeights
/-! True harmonic basis of the selected physical free singleton:
only a_down and exterior flavor 0 are excluded. Parametrize every
remaining occupation exactly by a three-flavor subset and the two
dotted derivative occupations with one nonnegative left occupation. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
abbrev HarmOcc:={t:Occupation // legal t.1 t.2 ∧ hEig t=0}
abbrev HarmParams:={p:Finset (Fin 4)×ℕ×ℕ // 0∉p.1 ∧ p.1.card≤p.2.1+p.2.2+2}
def paramOcc(s:Finset (Fin 4))(n m:ℕ):BI→₀ℕ:=
 Finsupp.single (.inl (0:Fin 2)) (n+m+2-s.card)+
 Finsupp.single (.inr (0:Fin 2)) n+Finsupp.single (.inr (1:Fin 2)) m
lemma param_a0(s:Finset (Fin 4))(n m:ℕ):paramOcc s n m (.inl 0)=n+m+2-s.card:=by
 simp [paramOcc,Finsupp.add_apply,Finsupp.single_apply]
lemma param_a1(s:Finset (Fin 4))(n m:ℕ):paramOcc s n m (.inl 1)=0:=by
 simp [paramOcc,Finsupp.add_apply,Finsupp.single_apply]
lemma param_b0(s:Finset (Fin 4))(n m:ℕ):paramOcc s n m (.inr 0)=n:=by
 simp [paramOcc,Finsupp.add_apply,Finsupp.single_apply]
lemma param_b1(s:Finset (Fin 4))(n m:ℕ):paramOcc s n m (.inr 1)=m:=by
 simp [paramOcc,Finsupp.add_apply,Finsupp.single_apply]
lemma param_na(s:Finset (Fin 4))(n m:ℕ):na (paramOcc s n m)=n+m+2-s.card:=by
 simp [na,Fin.sum_univ_two,param_a0,param_a1]
lemma param_nb(s:Finset (Fin 4))(n m:ℕ):nb (paramOcc s n m)=n+m:=by
 simp [nb,Fin.sum_univ_two,param_b0,param_b1]
def fromParams(p:HarmParams):HarmOcc:=⟨(paramOcc p.1.1 p.1.2.1 p.1.2.2,p.1.1),by
 constructor
 · unfold legal
   rw [param_na,param_nb]
   exact Nat.sub_add_cancel p.property.2
 · exact (hEig_zero _).2 ⟨param_a1 _ _ _,p.property.1⟩⟩
def toParams(t:HarmOcc):HarmParams:=⟨(t.1.2,t.1.1 (.inr 0),t.1.1 (.inr 1)),by
 constructor
 · exact ((hEig_zero _).1 t.property.2).2
 · have H:=t.property.1
   unfold legal nb at H
   rw [Fin.sum_univ_two] at H
   change t.val.2.card≤t.val.1 (.inr 0)+t.val.1 (.inr 1)+2
   omega⟩
theorem harm_param_a0(t:HarmOcc):
 t.1.1 (.inl 0)=t.1.1 (.inr 0)+t.1.1 (.inr 1)+2-t.1.2.card:=by
 have H:=t.property.1
 unfold legal na nb at H
 rw [Fin.sum_univ_two,Fin.sum_univ_two] at H
 rw [((hEig_zero _).1 t.property.2).1,add_zero] at H
 omega
def harmParamEquiv:HarmOcc≃HarmParams where
 toFun:=toParams
 invFun:=fromParams
 left_inv t:=by
  apply Subtype.ext
  apply Prod.ext
  · ext i
    rcases i with i|i <;>fin_cases i
    · change paramOcc t.val.2 (t.val.1 (.inr 0)) (t.val.1 (.inr 1)) (.inl 0)=t.val.1 (.inl 0)
      rw [param_a0,harm_param_a0 t]
    · change paramOcc t.val.2 (t.val.1 (.inr 0)) (t.val.1 (.inr 1)) (.inl 1)=t.val.1 (.inl 1)
      rw [param_a1,((hEig_zero _).1 t.property.2).1]
    · exact param_b0 _ _ _
    · exact param_b1 _ _ _
  · rfl
 right_inv p:=by
  apply Subtype.ext
  rcases p with ⟨⟨s,n,m⟩,h⟩
  simp [fromParams,toParams,param_b0,param_b1]
theorem harmonic_basis_mem(t:HarmOcc):basis t.val∈harmonicSpace:=by
 change physical (basis t.val) ∧ hOp (basis t.val)=0
 rcases t with ⟨⟨m,s⟩,h1,h2⟩
 constructor
 · unfold physical
   rw [central_read,(charge_zero_iff _ _).2 h1,zero_smul]
 · change hOp (basis (m,s))=0
   rw [h_read,h2]
   simp
theorem harmonic_actual_support(v:Fock):
 v∈harmonicSpace ↔ ∀t∈(basis.repr v).support,legal t.1 t.2∧hEig t=0:=by
 constructor
 · intro h t ht
   constructor
   · by_contra H
     exact (Finsupp.mem_support_iff.mp ht) ((actual_legal_support v).1 h.1 t H)
   · by_contra H
     have P:=h_zero_proj v h.2
     exact (Finsupp.mem_support_iff.mp ht) ((proj_support v).1 P t H)
 · intro h
   constructor
   · apply (actual_legal_support v).2
     intro t ht
     apply Finsupp.notMem_support_iff.mp
     exact fun H=>ht (h t H).1
   · have H:hProj v=v:=(proj_support v).2 (fun t ht=>Finsupp.notMem_support_iff.mp (fun e=>ht (h t e).2))
     rw [←H]
     exact proj_harmonic v
theorem harmonic_basis_independent:LinearIndependent ℂ (fun t:HarmOcc=>basis t.val):=
 basis.linearIndependent.comp Subtype.val Subtype.val_injective
theorem harmonic_basis_span:Submodule.span ℂ (Set.range (fun t:HarmOcc=>basis t.val))=harmonicSpace:=by
 apply le_antisymm
 · apply Submodule.span_le.mpr
   rintro _ ⟨t,rfl⟩
   exact harmonic_basis_mem t
 · intro v hv
   have H:∀t∈(basis.repr v).support,legal t.1 t.2∧hEig t=0:=(harmonic_actual_support v).1 hv
   have E:=basis.repr.symm_apply_apply v
   rw [Module.Basis.repr_symm_apply,Finsupp.linearCombination_apply] at E
   change (∑t∈(basis.repr v).support,basis.repr v t • basis t)=v at E
   rw [←E]
   apply Submodule.sum_mem
   intro t ht
   exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t,H t ht⟩,rfl⟩)
#print axioms harmParamEquiv
#print axioms harmonic_actual_support
#print axioms harmonic_basis_independent
#print axioms harmonic_basis_span
end AdS5CFT4.SUSY.Singleton.IndexDifferential
