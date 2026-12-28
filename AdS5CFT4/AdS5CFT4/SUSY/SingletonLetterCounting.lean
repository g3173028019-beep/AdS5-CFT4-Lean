import AdS5CFT4.SUSY.SingletonPhysicalLetters
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finsupp.Fintype
import Mathlib.SetTheory.Cardinal.Finite

/-! Actual count of the unrestricted one-site occupation basis
at fixed two bosonic doublet numbers and exterior degree.
The finite bijection is explicit; the physical C=0 towers
are then counted without a truncation in derivative order. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

abbrev Slice(a b c:ℕ):= {t:Occupation // na t.1=a ∧ nb t.1=b ∧ t.2.card=c}

def unpack(a b:ℕ)(x:Fin (a+1))(y:Fin (b+1)):BI→₀ℕ:=
 Finsupp.equivFunOnFinite.symm
  (fun i=>match i with
    | .inl i=>if i=0 then x.val else a-x.val
    | .inr i=>if i=0 then y.val else b-y.val)

lemma unpack_na(a b:ℕ)(x:Fin (a+1))(y:Fin (b+1)):na (unpack a b x y)=a:=by
 have H:=x.isLt
 simp [na,unpack,Fin.sum_univ_two]
 omega
lemma unpack_nb(a b:ℕ)(x:Fin (a+1))(y:Fin (b+1)):nb (unpack a b x y)=b:=by
 have H:=y.isLt
 simp [nb,unpack,Fin.sum_univ_two]
 omega

def sliceEquiv(a b c:ℕ):Slice a b c ≃
 Fin (a+1)×Fin (b+1)×{s:Finset (Fin 4)//s.card=c} where
 toFun t:=⟨⟨t.1.1 (.inl 0),by
    have H:=t.2.1
    simp [na,Fin.sum_univ_two] at H
    omega⟩,
   ⟨t.1.1 (.inr 0),by
    have H:=t.2.2.1
    simp [nb,Fin.sum_univ_two] at H
    omega⟩,⟨t.1.2,t.2.2.2⟩⟩
 invFun t:=⟨(unpack a b t.1 t.2.1,t.2.2.1),
   unpack_na a b _ _,unpack_nb a b _ _,t.2.2.2⟩
 left_inv t:=by
   apply Subtype.ext
   apply Prod.ext
   · apply Finsupp.ext
     intro i
     have HA:=t.2.1
     have HB:=t.2.2.1
     simp [na,Fin.sum_univ_two] at HA
     simp [nb,Fin.sum_univ_two] at HB
     rcases i with i|i <;>fin_cases i <;>simp [unpack] <;>omega
   · rfl
 right_inv t:=by
   rcases t with ⟨x,y,s⟩
   apply Prod.ext
   · apply Fin.ext
     simp [unpack]
   · apply Prod.ext
     · apply Fin.ext
       simp [unpack]
     · rfl

theorem slice_count(a b c:ℕ):Nat.card (Slice a b c)=(a+1)*(b+1)*Nat.choose 4 c:=by
 rw [Nat.card_congr (sliceEquiv a b c)]
 simp [Nat.card_eq_fintype_card,Fintype.card_finset_len,Nat.mul_assoc]

theorem legal_slice(a b c:ℕ)(h:a+c=b+2)(t:Slice a b c):legal t.1.1 t.1.2:=by
 unfold legal
 rw [t.2.1,t.2.2.1,t.2.2.2,h]

theorem tower_counts(k:ℕ):
 Nat.card (Slice (k+2) k 0)=(k+3)*(k+1) ∧
 Nat.card (Slice (k+1) k 1)=4*(k+2)*(k+1) ∧
 Nat.card (Slice k k 2)=6*(k+1)^2 ∧
 Nat.card (Slice k (k+1) 3)=4*(k+2)*(k+1) ∧
 Nat.card (Slice k (k+2) 4)=(k+1)*(k+3):=by
 simp only [slice_count,show Nat.choose 4 0=1 by decide,show Nat.choose 4 1=4 by decide,
   show Nat.choose 4 2=6 by decide,show Nat.choose 4 3=4 by decide,show Nat.choose 4 4=1 by decide]
 refine ⟨?_,?_,?_,?_,?_⟩ <;>ring

#print axioms slice_count
#print axioms legal_slice
#print axioms tower_counts
end AdS5CFT4.SUSY.Singleton
