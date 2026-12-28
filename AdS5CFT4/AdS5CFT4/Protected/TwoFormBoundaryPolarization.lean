import AdS5CFT4.Protected.IIBThreeFormChiralModes
/-! Actual four-dimensional increasing-slot wedge pairing relevant
to the first-order complex two-form boundary variation. The original
Lorentzian Hodge star is self-adjoint for the bilinear wedge pairing;
its ±i eigenspaces are bilinearly orthogonal, but complex conjugation
interchanges them. Consequently the Hermitian boundary variation
pairs only opposite chiral data. This is the finite tensor algebra of
the boundary term, not a derivation of its overall IIB coefficient
or a choice of holographic finite counterterms. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.BoundaryPolarization
open Finset Complex
open scoped BigOperators ComplexConjugate
abbrev BSlot:={I:Slot // isBoundary I}
def other:BSlot≃BSlot where
 toFun I:=⟨boundaryOther I.1,(boundary_complement I.1 I.2).1⟩
 invFun I:=⟨boundaryOther I.1,(boundary_complement I.1 I.2).1⟩
 left_inv I:=Subtype.ext (boundary_complement I.1 I.2).2.1
 right_inv I:=Subtype.ext (boundary_complement I.1 I.2).2.1
def wedgeSign(I:BSlot):ℤ:=sort5 I.1 (boundaryOther I.1)
lemma twice_other(I:BSlot):other (other I)=I:=other.left_inv I
set_option maxRecDepth 6000 in
lemma sym_sign:∀I:Slot,isBoundary I→sort5 (boundaryOther I) I=sort5 I (boundaryOther I):=by decide +kernel
lemma other_sign(I:BSlot):wedgeSign (other I)=wedgeSign I:=by
 change sort5 (boundaryOther I.1) (boundaryOther (boundaryOther I.1))=sort5 I.1 (boundaryOther I.1)
 rw [(boundary_complement I.1 I.2).2.1,sym_sign I.1 I.2]
def wedgePair(v w:Coeff):ℂ:=∑I:BSlot,(wedgeSign I:ℂ)*v I.1*w (other I).1
theorem actual_wedge_symmetric(v w:Coeff):wedgePair v w=wedgePair w v:=by
 unfold wedgePair
 rw [←Equiv.sum_comp other (fun I:BSlot=>(wedgeSign I:ℂ)*v I.1*w (other I).1)]
 apply sum_congr rfl;intro I _
 rw [other_sign,twice_other]
 ring
/-- Actual Lorentzian star is self-adjoint for the original wedge
bilinear. The sign includes the timelike inverse metric. -/
theorem original_star_adjoint(v w:Coeff):wedgePair (boundaryStar v) w=wedgePair v (boundaryStar w):=by
 unfold wedgePair
 rw [←Equiv.sum_comp other (fun I:BSlot=>(wedgeSign I:ℂ)*boundaryStar v I.1*w (other I).1)]
 apply sum_congr rfl;intro I _
 rw [other_sign,twice_other]
 unfold boundaryStar
 change _=(wedgeSign I:ℂ)*v I.1*((signA (other I).1ᶜ:ℂ)*w (other (other I)).1)
 rw [twice_other]
 change (wedgeSign I:ℂ)*((signA (other I).1ᶜ:ℂ)*v (other (other I)).1)*w I.1=_
 rw [twice_other]
 ring
lemma pair_left_scale(v w:Coeff)(c:ℂ):
 wedgePair (fun I=>c*v I) w=c*wedgePair v w:=by
 unfold wedgePair
 rw [mul_sum]
 apply sum_congr rfl;intro I _;ring
lemma pair_right_scale(v w:Coeff)(c:ℂ):
 wedgePair v (fun I=>c*w I)=c*wedgePair v w:=by
 rw [actual_wedge_symmetric,pair_left_scale,actual_wedge_symmetric w v]
lemma pair_left_add(v u w:Coeff):wedgePair (fun I=>v I+u I) w=wedgePair v w+wedgePair u w:=by
 unfold wedgePair;simp_rw [mul_add,add_mul,sum_add_distrib]
lemma pair_right_add(v u w:Coeff):wedgePair v (fun I=>u I+w I)=wedgePair v u+wedgePair v w:=by
 unfold wedgePair;simp_rw [mul_add,sum_add_distrib]
lemma pair_congr_left(v u w:Coeff)(H:∀I:BSlot,v I.1=u I.1):wedgePair v w=wedgePair u w:=by
 unfold wedgePair;apply sum_congr rfl;intro I _;rw [H I]
lemma pair_congr_right(v w u:Coeff)(H:∀I:BSlot,w I.1=u I.1):wedgePair v w=wedgePair v u:=by
 rw [actual_wedge_symmetric,pair_congr_left _ _ _ H,actual_wedge_symmetric u v]
lemma opposite_bilinear(v w:Coeff)
 (H:∀I:BSlot,Complex.I*boundaryStar v I.1=v I.1)
 (K:∀I:BSlot,Complex.I*boundaryStar w I.1= -w I.1):wedgePair v w=0:=by
 have A:wedgePair (fun I=>Complex.I*boundaryStar v I) w=wedgePair v w:=pair_congr_left _ _ _ H
 have B:wedgePair v (fun I=>Complex.I*boundaryStar w I)=wedgePair v (fun I=> -w I):=pair_congr_right _ _ _ K
 rw [pair_left_scale,original_star_adjoint] at A
 rw [pair_right_scale] at B
 have C:wedgePair v (fun I=> -w I)= -wedgePair v w:=by
   simpa only [neg_one_mul] using pair_right_scale v w (-1)
 rw [C] at B
 linear_combination (B-A)/2
theorem chiral_bilinear_orthogonal(v w:Coeff):wedgePair (chirPlus v) (chirMinus w)=0:=
 opposite_bilinear _ _ (fun I=>plus_eigen v I.1 I.2) (fun I=>minus_eigen w I.1 I.2)
lemma conjugate_chirality(v:Coeff)(I:BSlot)(ε:ℂ)(hε:conj ε=ε)
 (H:Complex.I*boundaryStar v I.1=ε*v I.1):
 Complex.I*boundaryStar (fun J=>conj (v J)) I.1= -ε*conj (v I.1):=by
 have D:=congrArg (fun z:ℂ=>conj z) H
 simp only [map_mul,Complex.conj_I,hε,boundaryStar,map_intCast] at D
 unfold boundaryStar
 linear_combination -D
/-- Original Hermitian wedge on two chiral sources of equal chirality
vanishes. Its off-diagonal block is the relevant symplectic pairing. -/
def hermitianWedge(v w:Coeff):ℂ:=wedgePair (fun I=>conj (v I)) w
theorem same_plus(v w:Coeff):hermitianWedge (chirPlus v) (chirPlus w)=0:=by
 unfold hermitianWedge
 rw [actual_wedge_symmetric]
 apply opposite_bilinear
 · intro I;exact plus_eigen w I.1 I.2
 · intro I
   have H:=conjugate_chirality (chirPlus v) I 1 (by simp) (by simpa using plus_eigen v I.1 I.2)
   simpa using H
theorem same_minus(v w:Coeff):hermitianWedge (chirMinus v) (chirMinus w)=0:=by
 unfold hermitianWedge
 apply opposite_bilinear
 · intro I
   have H:=conjugate_chirality (chirMinus v) I (-1) (by simp) (by simpa using minus_eigen v I.1 I.2)
   simpa using H
 · intro I;exact minus_eigen w I.1 I.2
lemma projectors_sum(v:Coeff)(I:Slot):chirPlus v I+chirMinus v I=v I:=by unfold chirPlus chirMinus;ring
/-- The actual component wedge entering a first-order boundary
variation is a cross-pairing between opposite chiral components. -/
theorem boundary_variation_cross(v δv:Coeff):
 hermitianWedge v δv=hermitianWedge (chirPlus v) (chirMinus δv)+hermitianWedge (chirMinus v) (chirPlus δv):=by
 unfold hermitianWedge
 have A:(fun I=>conj (v I))=(fun I=>conj (chirPlus v I)+conj (chirMinus v I)):=by
   funext I;rw [←map_add,projectors_sum]
 have B:δv=(fun I=>chirPlus δv I+chirMinus δv I):=by funext I;rw [projectors_sum]
 conv_lhs => rw [A,B]
 rw [pair_left_add,pair_right_add,pair_right_add]
 have P:=same_plus v δv
 have M:=same_minus v δv
 unfold hermitianWedge at P M
 rw [P,M,zero_add,add_zero]
end AdS5CFT4.Protected.KK.ThreeForm.BoundaryPolarization
#print axioms AdS5CFT4.Protected.KK.ThreeForm.BoundaryPolarization.original_star_adjoint
#print axioms AdS5CFT4.Protected.KK.ThreeForm.BoundaryPolarization.boundary_variation_cross
