import AdS5CFT4.Perturbative.BMNFreePhysicalCount
import AdS5CFT4.Perturbative.BMNFreeGapDictionary

/-! Complete physical finite-length Fourier-weighted
leading free Wick coefficient for a parent with two
distinct impurities and a two-impurity daughter plus a
pure vacuum daughter. All parent and daughter impurity
separations appear in the original sum. The just-proved
actual count theorem removes all nonphysical gaps;
the surviving actual color coefficients are exactly
the two measured gap-family start sums. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Finset Equiv Equiv.Perm
open AdS5CFT4.Perturbative.PPThreeSew
open scoped Classical

def childY {J₁:ℕ}(k:Fin (J₁+1)):Fin ((J₁+1)+1):=⟨k.val+1,by omega⟩
theorem childY_pos {J₁:ℕ}(k:Fin (J₁+1)):0 < (childY k).val:=by change 0 < k.val+1;omega

def physicalFlavorPhase(n m:ℤ)(J₁ K l k:ℕ):ℂ:=
  phase ((m:ℝ)*(k:ℝ)/J₁-(n:ℝ)*(l:ℝ)/(J₁+K))

def literalLeadingPair(n m:ℤ)(J₁ b:ℕ)
    (e:DaughterSites (J₁+1) b≃WordSites (J₁+1) b):ℂ:=
  ∑k:Fin (J₁+1),∑l:Fin (J₁+(b+1)+1),
    (cutCount (daughterFlavor (childY k)∘e.symm) (fun i=>parentLetter l.val i.val)
        (finRotate (((J₁+1)+1)+(b+1)))
        (e.permCongr (daughterRotation (J₁+1) b)):ℂ)*
      physicalFlavorPhase n m J₁ (b+1) l.val k.val

theorem actual_two_gap_summand(n m:ℤ)(J₁ b:ℕ)
    (e:DaughterSites (J₁+1) b≃WordSites (J₁+1) b)
    (k:Fin (J₁+1))(l:Fin (J₁+(b+1)+1)):
    (cutCount (daughterFlavor (childY k)∘e.symm) (fun i=>parentLetter l.val i.val)
        (finRotate (((J₁+1)+1)+(b+1)))
        (e.permCongr (daughterRotation (J₁+1) b)):ℂ)*
      physicalFlavorPhase n m J₁ (b+1) l.val k.val=
    (if l=⟨k.val,by omega⟩ then
      ((b+1:ℕ):ℂ)*((J₁-k.val+1:ℕ):ℂ)*physicalFlavorPhase n m J₁ (b+1) k.val k.val else 0)+
    (if l=⟨k.val+(b+1),by omega⟩ then
      ((b+1:ℕ):ℂ)*((k.val+1:ℕ):ℂ)*physicalFlavorPhase n m J₁ (b+1) (k.val+(b+1)) k.val else 0):=by
  by_cases A:l.val=k.val
  · have E:l=(⟨k.val,by omega⟩:Fin (J₁+(b+1)+1)):=Fin.ext A
    have F:l≠(⟨k.val+(b+1),by omega⟩:Fin (J₁+(b+1)+1)):=by
      intro H;have W:=congrArg Fin.val H;change l.val=k.val+(b+1) at W;omega
    rw [if_pos E,if_neg F,add_zero,A]
    have H:=actual_second_gap_count (childY k) (childY_pos k) e
    change cutCount (daughterFlavor (childY k)∘e.symm) (fun i=>parentLetter (k.val+1-1) i.val)
       _ _=(b+1)*((J₁+1)+1-(k.val+1)) at H
    rw [show k.val+1-1=k.val by omega,show (J₁+1)+1-(k.val+1)=J₁-k.val+1 by omega] at H
    rw [H,Nat.cast_mul]
  · by_cases B:l.val=k.val+(b+1)
    · have E:l=(⟨k.val+(b+1),by omega⟩:Fin (J₁+(b+1)+1)):=Fin.ext B
      have F:l≠(⟨k.val,by omega⟩:Fin (J₁+(b+1)+1)):=fun H=>A (congrArg Fin.val H)
      rw [if_neg F,if_pos E,zero_add,B]
      have H:=actual_first_gap_count (childY k) (childY_pos k) e
      change cutCount (daughterFlavor (childY k)∘e.symm) (fun i=>parentLetter (k.val+1+b) i.val)
        _ _=(b+1)*(k.val+1) at H
      rw [show k.val+1+b=k.val+(b+1) by omega] at H
      rw [H,Nat.cast_mul]
    · have E:l≠(⟨k.val,by omega⟩:Fin (J₁+(b+1)+1)):=fun H=>A (congrArg Fin.val H)
      have F:l≠(⟨k.val+(b+1),by omega⟩:Fin (J₁+(b+1)+1)):=fun H=>B (congrArg Fin.val H)
      rw [if_neg E,if_neg F,add_zero]
      have H:=actual_other_gap_zero (childY k) (childY_pos k) l.val
        (by change l.val≠k.val+1+b;omega) (by change l.val≠k.val+1-1;omega) e
      rw [H,Nat.cast_zero,zero_mul]

theorem actual_full_weighted_pair(n m:ℤ)(J₁ b:ℕ)
    (e:DaughterSites (J₁+1) b≃WordSites (J₁+1) b):
    literalLeadingPair n m J₁ b e=((b+1:ℕ):ℂ)*physicalGapFamily n m J₁ (b+1):=by
  unfold literalLeadingPair physicalGapFamily
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  simp_rw [actual_two_gap_summand n m J₁ b e k,sum_add_distrib]
  rw [sum_ite_eq',sum_ite_eq']
  simp only [mem_univ,if_true]
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    second_starts_count (by omega:k.val≤J₁) (by omega),first_starts_count (by omega:k.val≤J₁)]
  unfold physicalFlavorPhase physicalStep
  push_cast
  have E:(m:ℝ)*k.val/J₁-(n:ℝ)*k.val/(J₁+(b+1))=
      ((m:ℝ)/J₁-(n:ℝ)/(J₁+(b+1)))*k.val:=by ring
  rw [E]
  ring

#print axioms actual_two_gap_summand
#print axioms actual_full_weighted_pair
end AdS5CFT4.Perturbative.BMNFreeSplit
