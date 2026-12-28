import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
/-! The actual signed ordered product of five anticommuting
ring-valued factors. Prove via the genuine adjacent transposition
generation of S5, not an unchecked permutation enumeration. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding
open Equiv

def prodFive {R:Type*}[Ring R](A:Fin 5→R):R:=A 0*A 1*A 2*A 3*A 4

def PairAnti {R:Type*}[Ring R](A:Fin 5→R):Prop:=∀i j,i≠j→A i*A j= -(A j*A i)

theorem actual_adjacent_neg {R:Type*}[Ring R](A:Fin 5→R)(h:PairAnti A)(i:Fin 4):
    prodFive (A∘Equiv.swap i.castSucc i.succ)= -prodFive A:=by
  fin_cases i
  · change A 1*A 0*A 2*A 3*A 4= -(A 0*A 1*A 2*A 3*A 4)
    rw [h 1 0 (by decide)]
    noncomm_ring
  · change A 0*A 2*A 1*A 3*A 4= -(A 0*A 1*A 2*A 3*A 4)
    calc
      _=A 0*(A 2*A 1)*A 3*A 4:=by noncomm_ring
      _=_:=by rw [h 2 1 (by decide)];noncomm_ring
  · change A 0*A 1*A 3*A 2*A 4= -(A 0*A 1*A 2*A 3*A 4)
    calc
      _=A 0*A 1*(A 3*A 2)*A 4:=by noncomm_ring
      _=_:=by rw [h 3 2 (by decide)];noncomm_ring
  · change A 0*A 1*A 2*A 4*A 3= -(A 0*A 1*A 2*A 3*A 4)
    calc
      _=A 0*A 1*A 2*(A 4*A 3):=by noncomm_ring
      _=_:=by rw [h 4 3 (by decide)];noncomm_ring

def signInt(σ:Perm (Fin 5)):ℤ:=(Perm.sign σ:ℤˣ)
theorem sign_mul(σ τ:Perm (Fin 5)):signInt (σ*τ)=signInt σ*signInt τ:=by
  unfold signInt
  rw [map_mul]
  rfl

theorem actual_adjacent_sign(i:Fin 4):signInt (Equiv.swap i.castSucc i.succ)=-1:=by
  unfold signInt
  rw [Equiv.Perm.sign_swap (by
    intro e
    have E:=congrArg Fin.val e
    exact (Nat.ne_of_lt (Nat.lt_succ_self i.val)) E)]
  rfl

theorem actual_product_perm {R:Type*}[Ring R](A:Fin 5→R)(h:PairAnti A)(σ:Perm (Fin 5)):
    prodFive (A∘σ)=signInt σ • prodFive A:=by
  let good:Submonoid (Perm (Fin 5)):=
    {carrier:={σ|∀(B:Fin 5→R),PairAnti B→prodFive (B∘σ)=signInt σ • prodFive B}
     one_mem':=by intro B hB; simp [signInt]
     mul_mem':=by
       intro σ τ hσ hτ B hB
       have hr:PairAnti (B∘σ):=fun i j hij=>hB (σ i) (σ j) (σ.injective.ne hij)
       change prodFive ((B∘σ)∘τ)=_
       rw [hτ _ hr,hσ _ hB,sign_mul,←mul_zsmul,mul_comm]}
  have H:Submonoid.closure (Set.range fun i:Fin 4=>Equiv.swap i.castSucc i.succ)≤good:=
    Submonoid.closure_le.mpr (by
      rintro _ ⟨i,rfl⟩ B hB
      rw [actual_adjacent_neg B hB,actual_adjacent_sign,neg_one_zsmul])
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at H
  exact H (show σ∈(⊤:Submonoid _) from trivial) A h

#print axioms actual_adjacent_neg
#print axioms actual_product_perm
end AdS5CFT4.Moduli.YukawaWinding
