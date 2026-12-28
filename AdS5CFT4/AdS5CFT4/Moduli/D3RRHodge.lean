import AdS5CFT4.Moduli.D3Flux

/-! Oriented pseudo-orthonormal ten-frame, time coordinate 0, product
orientation vol_A∧vol_S. Exterior powers use all increasing subsets,
i.e. the usual wedge basis. The Hodge equation is tested against *all*
five-forms via α∧⋆β = ⟨α,β⟩vol₁₀. In this orientation ⋆vol_S=−vol_A.
The D3 magnetic RR component is taken positive. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.RR
open Finset
open scoped BigOperators
abbrev IX:=Fin 10
abbrev Sub (k:ℕ) := {s:Finset IX // s.card=k}
abbrev Form (k:ℕ) := Sub k→ℝ
def aSet : Finset IX := univ.filter (fun i↦i.val<5)
def sSet : Finset IX := aSetᶜ
def A5 : Sub 5 := ⟨aSet,by decide⟩
def S5 : Sub 5 := ⟨sSet,by decide⟩
def comp5 (I:Sub 5) : Sub 5 := ⟨I.1ᶜ,by simp [Finset.card_compl,I.2]⟩
theorem involute (I:Sub 5) : comp5 (comp5 I)=I := Subtype.ext (compl_compl _)
theorem comp_A : comp5 A5=S5 := rfl
theorem comp_S : comp5 S5=A5 := involute A5

/-- Sign of the sorting permutation of I followed by J. -/
def shuffle (I J:Finset IX) : ℤ := (-1)^((I.product J).filter (fun (p : IX × IX) ↦ p.2 < p.1)).card
def eta (i:IX) : ℤ := if i=0 then -1 else 1
def raising {k:ℕ} (I:Sub k) : ℤ := ∏i∈I.1,eta i
def volumeGen {k:ℕ} (I:Sub k) : Form k := fun J↦if J=I then 1 else 0
def wedgeTop (α β:Form 5) := ∑I:Sub 5,(shuffle I.1 (comp5 I).1:ℝ)*α I*β (comp5 I)
def inducedInner {k:ℕ} (α β:Form k) := ∑I:Sub k,(raising I:ℝ)*α I*β I
def HodgePair (β γ:Form 5) := ∀α:Form 5,wedgeTop α γ=inducedInner α β

theorem wedge_vol (α:Form 5) (J:Sub 5) :
    wedgeTop α (volumeGen J)=(shuffle (comp5 J).1 J.1:ℝ)*α (comp5 J) := by
  have iff (I:Sub 5) : comp5 I=J ↔ I=comp5 J := by
    constructor <;> intro e
    · rw [←e,involute]
    · rw [e,involute]
  simp [wedgeTop,volumeGen,iff,mul_ite,involute]

theorem inner_vol {k:ℕ} (α:Form k) (J:Sub k) :
    inducedInner α (volumeGen J)=(raising J:ℝ)*α J := by
  simp [inducedInner,volumeGen,mul_ite]

theorem orientation : shuffle A5.1 S5.1=1 ∧ shuffle S5.1 A5.1= -1 ∧
    raising A5= -1 ∧ raising S5=1 := by decide

theorem hodge_sectors :
    HodgePair (volumeGen S5) (fun I↦ -volumeGen A5 I) ∧
    HodgePair (volumeGen A5) (fun I↦ -volumeGen S5 I) := by
  obtain ⟨p,m,a,s⟩:=orientation
  constructor <;> intro α
  · have neg : wedgeTop α (fun I↦ -volumeGen A5 I)= -wedgeTop α (volumeGen A5) := by
      simp [wedgeTop,Finset.sum_neg_distrib]
    rw [neg,wedge_vol,comp_A,inner_vol,m,s]; norm_num
  · have neg : wedgeTop α (fun I↦ -volumeGen S5 I)= -wedgeTop α (volumeGen S5) := by
      simp [wedgeTop,Finset.sum_neg_distrib]
    rw [neg,wedge_vol,comp_S,inner_vol,p,a]; norm_num

def F5 (f:ℝ) : Form 5 := fun I↦f*(volumeGen S5 I-volumeGen A5 I)

theorem star_selfdual (f:ℝ) : HodgePair (F5 f) (F5 f) := by
  obtain ⟨p,m,a,s⟩:=orientation; intro α
  have l : wedgeTop α (F5 f)=f*(wedgeTop α (volumeGen S5)-wedgeTop α (volumeGen A5)) := by
    simp only [wedgeTop,F5,Finset.mul_sum,mul_sub,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro I _; ring
  have r : inducedInner α (F5 f)=f*(inducedInner α (volumeGen S5)-inducedInner α (volumeGen A5)) := by
    simp only [inducedInner,F5,Finset.mul_sum,mul_sub,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro I _; ring
  rw [l,r,wedge_vol,wedge_vol,inner_vol,inner_vol,comp_S,comp_A,p,m,a,s]; push_cast; ring

theorem flux_null_norm (f:ℝ) : inducedInner (F5 f) (F5 f)=0 := by
  obtain ⟨_,_,a,s⟩:=orientation
  have eqn : inducedInner (F5 f) (F5 f)=f*(inducedInner (F5 f) (volumeGen S5)-inducedInner (F5 f) (volumeGen A5)) := by
    unfold inducedInner
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro I _; change _*(f*(_-_))=_; ring
  rw [eqn,inner_vol,inner_vol,s,a]
  have ne : S5≠A5 := by decide
  simp [F5,volumeGen,ne,ne.symm]

#print axioms star_selfdual
#print axioms flux_null_norm
end AdS5CFT4.Moduli.IIB.RR
