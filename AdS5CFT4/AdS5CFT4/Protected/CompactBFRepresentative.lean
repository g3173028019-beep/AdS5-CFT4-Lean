import AdS5CFT4.Protected.CompactBFPhysical
import AdS5CFT4.Protected.CompactBFWedge

/-! Standard oriented c∧db representative of the actual compact
BF action, with the full local boundary derivative retained. All real
kinetic factors and topological coefficient come from the original
G3 action and self-dual five-form equation; global differential
characters and integral periods of b,c are physical inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Finset
open scoped BigOperators

def repDensity(L G10 α gs:ℝ)(b c:RealField)(x:Chart):ℝ:=
 -(aB L G10 α/2)*realPair (aScale L x) 3 (dR b x) (dR b x)-
 (aC L G10 α gs/2)*realPair (aScale L x) 3 (dR c x) (dR c x)+
 level L G10 α gs*realWedge (c x) (dR b x)

theorem actual_compact_representative{L:ℝ}(hL:0<L)(G10 α gs:ℝ)(b c:RealField)(x:Chart)(hx:0<x 4)
 (h:smoothAt (compactPair (β α) gs b c) x)
 (hb:∀y I,DifferentiableAt ℝ (fun y=>b y I) y)
 (hc:∀y I,DifferentiableAt ℝ (fun y=>c y I) y):
 η L G10*(Action.quadratic (aScale L x) (4/L) 0 (compactPair (β α) gs b c x) (massOp L (compactPair (β α) gs b c) x)).re=
 repDensity L G10 α gs b c x-level L G10 α gs/2*dR (wedge4 b c) x univ:=by
 rw [actual_physical_density hL G10 α gs b c x hx h hb hc,actual_top_Leibniz b c x (hb x) (hc x)]
 unfold repDensity;ring

set_option maxRecDepth 7000 in
lemma star_wedge_sign:∀I:Slot,I.card=2→sort5 I Iᶜ*signA Iᶜ=(if (0:Idx)∈Iᶜ then -1 else 1):=by decide +kernel
lemma timeSign_real(I:Slot):timeSign I=((if (0:Idx)∈I then (-1:ℤ) else 1):ℝ):=by unfold timeSign;split_ifs <;>norm_num
/-- The literal 3-form kinetic contraction equals the oriented real
wedge of the actual curved Hodge 3→2 with the other 3-form. -/
theorem actual_pair_wedge(L:ℝ)(b c:RealField)(x:Chart):
 realPair (aScale L x) 3 (b x) (c x)=realWedge (starR L 3 c x) (b x):=by
 unfold realPair realWedge starR
 rw [←Equiv.sum_comp Action.complementEquiv (fun I:Slot=>if I.card=3 then hScale (aScale L x) 3*timeSign I*b x I*c x I else 0)]
 apply sum_congr rfl;intro I hi
 change (if Iᶜ.card=3 then hScale (aScale L x) 3*timeSign Iᶜ*b x Iᶜ*c x Iᶜ else 0)=_
 by_cases H:I.card=2
 · rw [if_pos (by simp [card_compl,H]),if_pos H,timeSign_real]
   have E:(sort5 I Iᶜ:ℝ)*(signA Iᶜ:ℝ)=((if (0:Idx)∈Iᶜ then (-1:ℤ) else 1):ℝ):=by exact_mod_cast star_wedge_sign I H
   linear_combination -hScale (aScale L x) 3*b x Iᶜ*c x Iᶜ*E
 · have N:Iᶜ.card≠3:=by rw [card_compl];simp;intro E;apply H;omega
   simp [H,N]
#print axioms actual_compact_representative
#print axioms actual_pair_wedge
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
