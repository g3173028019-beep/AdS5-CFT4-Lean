import AdS5CFT4.Localization.MixedColorTensorWard
import Mathlib.Data.Nat.Choose.Cast
/-! # Count the actual active pair and spectator Wick contractions
In the flavor projection used for weak 22pp, independently choose the
two active slots on either side and biject the p−2 spectator slots.
The genuine pair color Ward is uniform under these permutations.
The resulting marked coefficient is Np/4 times the full Wick color
norm, in the same external normalization.
-/
noncomputable section
open Complex Finset Matrix
namespace AdS5CFT4.Localization.MixedColor
variable{ι:Type*}[Fintype ι][DecidableEq ι]{N:ℕ}

theorem pair_any(F G:Form N ι){k l a b:ι}(KL:k≠l)(AB:a≠b):
    pairColor F G k l=pairColor F G a b:=by
  let e:=Equiv.swap k a
  have A:e k=a:=Equiv.swap_apply_left _ _
  have B:a≠e l:=fun h↦KL (e.injective (A.trans h))
  let f:=Equiv.swap (e l) b
  have H:f a=a:=Equiv.swap_apply_of_ne_of_ne B AB
  have J:f (e l)=b:=Equiv.swap_apply_left _ _
  rw [simultaneous_permute F G k l e,A,simultaneous_permute F G a (e l) f,H,J]

theorem H1_any(F G:Form N ι){k l a b:ι}(KL:k≠l)(AB:a≠b):H1 F G k l=H1 F G a b:=by
  rw [H1,H1,pair_any F G KL AB]

def activeSet(ι:Type*)[Fintype ι][DecidableEq ι]:Finset (Finset ι):=
  (univ:Finset ι).powersetCard 2

abbrev Active(ι:Type*)[Fintype ι][DecidableEq ι]:=↥(activeSet ι)

theorem active_exists(s:Active ι):∃ k l:ι,k≠l ∧ s.val={k,l}:=
  card_eq_two.mp (mem_powersetCard.mp s.property).2

def firstActive(s:Active ι):ι:=(active_exists s).choose
def secondActive(s:Active ι):ι:=(active_exists s).choose_spec.choose
theorem distinct_active(s:Active ι):firstActive s≠secondActive s:=
  (active_exists s).choose_spec.choose_spec.1

def wickColor(F G:Form N ι)(c:ℂ):ℂ:=
  c*((1/2:ℂ)^(Fintype.card ι))*
    ∑σ:Equiv.Perm ι,∑v:ι→UnitIndex N,F.read (direct v)*G.read (mirrored (v ∘ σ))

theorem wickCount(F G:Form N ι)(c:ℂ):
    wickColor F G c=c*((Fintype.card ι).factorial:ℂ)*innerColor F G:=by
  unfold wickColor innerColor paired
  have H(σ:Equiv.Perm ι)(v:ι→UnitIndex N):G.read (mirrored (v ∘ σ))=G.read (mirrored v):=
    G.symm σ (mirrored v)
  simp only [H,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm]
  ring

def markedColor(F G:Form N ι)(c:ℂ):ℂ:=
  c*∑_L:Active ι,∑R:Active ι,∑_σ:Equiv.Perm (Fin (Fintype.card ι-2)),
    H1 F G (firstActive R) (secondActive R)

theorem markedCount(F G:Form N ι)(c:ℂ){k l:ι}(KL:k≠l):
    markedColor F G c=c*(((Fintype.card ι).choose 2:ℕ):ℂ)^2*
      (((Fintype.card ι-2:ℕ).factorial:ℕ):ℂ)*H1 F G k l:=by
  unfold markedColor
  have H(R:Active ι):H1 F G (firstActive R) (secondActive R)=H1 F G k l:=
    H1_any F G (distinct_active R) KL
  simp only [H,sum_const,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin,Fintype.card_coe,activeSet,card_powersetCard,card_univ]
  ring

theorem marked_ratio(F G:Form N ι)(c:ℂ){k l:ι}(KL:k≠l)(P:2≤Fintype.card ι):
    4*markedColor F G c=(N:ℂ)*Fintype.card ι*wickColor F G c:=by
  let p:=Fintype.card ι
  have H:=original_pair_Casimir F G KL
  rw [markedCount F G c KL,wickCount]
  change 4*(c*((p.choose 2:ℕ):ℂ)^2*(((p-2:ℕ).factorial:ℕ):ℂ)*H1 F G k l)=
    (N:ℂ)*(p:ℂ)*(c*(p.factorial:ℂ)*innerColor F G)
  have Z:(p.choose 2:ℂ)=(p:ℂ)*((p-1:ℕ):ℂ)/2:=by
    rw [Nat.cast_choose_two,Nat.cast_sub (by omega:1≤p),Nat.cast_one]
  have J:(p.factorial:ℂ)=(p:ℂ)*((p-1:ℕ):ℂ)*((p-2).factorial:ℂ):=by
    obtain ⟨n,E⟩:∃n,p=n+2:=⟨p-2,by omega⟩
    rw [E]
    norm_num [Nat.factorial_succ,Nat.add_sub_cancel,Nat.add_sub_assoc]
    ring
  rw [Z,J]
  change (((p-1:ℕ):ℂ))*H1 F G k l=(N:ℂ)*innerColor F G at H
  linear_combination c*(p:ℂ)^2*((p-1:ℕ):ℂ)*((p-2).factorial:ℂ)*H

#print axioms marked_ratio
#print axioms wickCount
end AdS5CFT4.Localization.MixedColor
