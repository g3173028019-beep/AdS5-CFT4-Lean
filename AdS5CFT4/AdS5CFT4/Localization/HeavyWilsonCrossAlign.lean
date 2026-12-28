import AdS5CFT4.Localization.HeavyWilsonCrossNorm
/-! Finite occupation alignment from genuine finite bijections,
not an assumed sorted Young diagram. The result classifies all
injective ordered pairs into two-missing zero, equal sets, or
one genuine replacement, including the orientation of the aligned
Slater wave. -/
noncomputable section
open Finset Real
namespace AdS5CFT4.Localization.HeavyWilsonCross
open ChiralArbitrary ChiralSlater

theorem aligned_same{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)
    (H:∀i,∃j,a i=b j):∃p:Equiv.Perm (Fin N),a=b∘p:=by
  classical
  let f:Fin N→Fin N:=fun i↦Classical.choose (H i)
  have E(i:Fin N):a i=b (f i):=Classical.choose_spec (H i)
  have F:Function.Injective f:=by
    intro i j T;exact A ((E i).trans ((congrArg b T).trans (E j).symm))
  exact ⟨Equiv.ofBijective f ⟨F,Finite.surjective_of_injective F⟩,funext E⟩

theorem same_symmetric{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)
    (H:∀i,∃j,a i=b j):∀j,∃i,b j=a i:=by
  obtain ⟨p,E⟩:=aligned_same A H
  intro j
  refine ⟨p.symm j,?_⟩
  rw [E,Function.comp_apply,p.apply_symm_apply]

theorem aligned_one{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)(k l:Fin N)
    (K:missing a b k)(L:missing b a l)(H:∀i,i≠k→∃j,a i=b j):
    ∃p:Equiv.Perm (Fin N),p k=l ∧ (∀i,i≠k→a i=b (p i)) ∧ a k≠b (p k):=by
  classical
  let f:Fin N→Fin N:=fun i↦if E:i=k then l else Classical.choose (H i E)
  have Fk:f k=l:=by simp [f]
  have F(i:Fin N)(I:i≠k):a i=b (f i):=by
    simp only [f,dif_neg I]
    exact Classical.choose_spec (H i I)
  have P:Function.Injective f:=by
    intro i j E
    by_cases I:i=k
    · subst i
      by_contra J
      rw [Fk] at E
      exact L j ((congrArg b E).trans (F j (fun e↦J e.symm)).symm)
    · by_cases J:j=k
      · subst j
        rw [Fk] at E
        exact False.elim (L i ((congrArg b E).symm.trans (F i I).symm))
      · exact A ((F i I).trans ((congrArg b E).trans (F j J).symm))
  let p:Equiv.Perm (Fin N):=Equiv.ofBijective f ⟨P,Finite.surjective_of_injective P⟩
  exact ⟨p,Fk,F,K (p k)⟩
theorem classify{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)(B:Function.Injective b):
    (∀t:ℝ,cross a b t=0) ∨
    (∃p:Equiv.Perm (Fin N),a=b∘p) ∨
    (∃(p:Equiv.Perm (Fin N))(k:Fin N),(∀i,i≠k→a i=b (p i)) ∧ a k≠b (p k)):=by
  classical
  by_cases T:∃i j:Fin N,i≠j∧missing a b i∧missing a b j
  · obtain ⟨i,j,E,I,J⟩:=T
    exact Or.inl (two_missing_zero a b E I J)
  by_cases U:∃i j:Fin N,i≠j∧missing b a i∧missing b a j
  · obtain ⟨i,j,E,I,J⟩:=U
    exact Or.inl (two_missing_other_zero a b E I J)
  by_cases V:∀i:Fin N,∃j:Fin N,a i=b j
  · exact Or.inr (Or.inl (aligned_same A V))
  have W:¬∀j:Fin N,∃i:Fin N,b j=a i:=fun H↦V (same_symmetric B H)
  push_neg at V W
  obtain ⟨k,K⟩:=V
  obtain ⟨l,L⟩:=W
  have E:∀i:Fin N,i≠k→∃j,a i=b j:=by
    intro i I
    by_contra! H;exact T ⟨i,k,I,H,K⟩
  obtain ⟨p,_,C,D⟩:=aligned_one A k l K L E
  exact Or.inr (Or.inr ⟨p,k,C,D⟩)

/-- A direct normalized readout in the third possible case, with
the actual sign rather than assuming a positive matrix element. -/
theorem aligned_unit_value{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)(B:Function.Injective b)
    (p:Equiv.Perm (Fin N))(k:Fin N)(C:∀i,i≠k→a i=b (p i))(D:a k≠b (p k))(t:ℝ):
    eps p*unitCross a b t=
      hermiteGram (a k) (b (p k)) t/((N:ℝ)*sqrt (((a k).factorial:ℝ)*((b (p k)).factorial:ℝ))):=by
  rw [←unit_right_permuted _ _ B p]
  exact unit_replacement A (B.comp p.injective) k C D t

#print axioms aligned_same
#print axioms classify
#print axioms aligned_unit_value
end AdS5CFT4.Localization.HeavyWilsonCross
