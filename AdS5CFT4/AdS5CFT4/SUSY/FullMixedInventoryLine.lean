import AdS5CFT4.SUSY.FullMixedWordOccupations
/-! One exact combined bosonic/exterior inventory has at
most one Fock coefficient. In particular a masked finite
sum of actual words lives on a single line, possibly zero.
No assumption about odd-order signs or nonvanishing. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open DerivativeFermion (ixEquiv)
open Finset
open scoped Classical BigOperators

lemma equal_basis_counts {K L N:ℕ}(o v:Occ K N)(s t:FS L N)
    (H:basisCount o s=basisCount v t):o=v ∧ s=t:=by
  constructor
  · apply Finsupp.ext
    intro p
    rcases p with ⟨a,i,j⟩
    exact congrFun H (Sum.inl a,i,j)
  · ext i
    obtain ⟨p,rfl⟩:∃p,ixEquiv L N p=i:=⟨(ixEquiv L N).symm i,(ixEquiv L N).apply_symm_apply i⟩
    rcases p with ⟨a,j,k⟩
    have E:=congrFun H (Sum.inr a,j,k)
    change (if ixEquiv L N (a,j,k)∈s then 1 else 0)=(if ixEquiv L N (a,j,k)∈t then 1 else 0) at E
    by_cases A:ixEquiv L N (a,j,k)∈s <;> by_cases B:ixEquiv L N (a,j,k)∈t <;>simp_all

def inventoryMask {K L N:ℕ}(ctr:MMode K L N→ℕ):Op K L N:=
  basisMask (fun o s=>basisCount o s=ctr)

theorem inventory_word {K L N:ℕ}(ctr:MMode K L N→ℕ)(w:Word K L N):
    inventoryMask ctr (wordState w)=
      if (fun p=>w.count p)=ctr then wordState w else 0:=by
  have T:=mask_word (fun c=>c=ctr) w
  by_cases H:(fun p=>w.count p)=ctr <;>
    simpa [inventoryMask,H] using T

theorem inventory_line {K L N:ℕ}(ctr:MMode K L N→ℕ):
    ∃u:Mix K L N,∀w:Word K L N,∃c:ℂ,inventoryMask ctr (wordState w)=c • u:=by
  by_cases E:∃(o:Occ K N)(s:FS L N),basisCount o s=ctr
  · obtain ⟨o,s,E⟩:=E
    refine ⟨basisState o s,fun w=>?_⟩
    rcases word_occupations w with H|⟨v,t,c,H,D⟩
    · exact ⟨0,by rw [H,map_zero,zero_smul]⟩
    · rw [H,map_smul,inventoryMask,mask_basis]
      by_cases B:basisCount v t=ctr
      · obtain ⟨rfl,rfl⟩:=equal_basis_counts v o t s (B.trans E.symm)
        exact ⟨c,by rw [if_pos B]⟩
      · exact ⟨0,by rw [if_neg B,smul_zero,zero_smul]⟩
  · refine ⟨0,fun w=>⟨0,?_⟩⟩
    rcases word_occupations w with H|⟨v,t,c,H,D⟩
    · rw [H,map_zero,zero_smul]
    · rw [H,map_smul,inventoryMask,mask_basis,if_neg (fun B=>E ⟨v,t,B⟩),smul_zero,zero_smul]

theorem inventory_sum_line {K L N:ℕ}(ctr:MMode K L N→ℕ):
    ∃u:Mix K L N,∀{ι:Type*}(s:Finset ι)(w:ι→Word K L N),
      ∃c:ℂ,inventoryMask ctr (∑i∈s,wordState (w i))=c • u:=by
  obtain ⟨u,H⟩:=inventory_line ctr
  refine ⟨u,?_⟩
  intro ι s w
  choose c HC using fun i=>H (w i)
  refine ⟨∑i∈s,c i,?_⟩
  rw [map_sum,Finset.sum_smul]
  simp only [HC]
#print axioms equal_basis_counts
#print axioms inventory_sum_line
end AdS5CFT4.SUSY.FullMixed
