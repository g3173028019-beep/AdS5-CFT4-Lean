import AdS5CFT4.Moduli.TenS5ChiralHermitianTensorGram
noncomputable section
namespace AdS5CFT4.Moduli.ChiralHolomorphic
open Finset Complex AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianHessian (alpha_first alpha_last beta_first beta_last)
open AdS5CFT4.Moduli.TensorChiralSource (Slot6 Coeff slots6 ix6 star6 sgn6 plus compEmb actual_complements actual_plus_eigen)
open scoped BigOperators
/-- Arbitrary real ambient threeform (20 reals) and its +i chiral
Ω=α−i*α. Original oriented slot basis of the checked spherical uplift. -/
def c3(A:AData)(a b c:Axis):ℂ:=(alpha A a b c:ℂ)-I*(beta A a b c:ℂ)
def slotAlpha(A:AData):Coeff:=fun S=>(A (mask S):ℂ)
def slotOmega(A:AData):Coeff:=fun S=>2*plus (slotAlpha A) S
lemma c3_first(A:AData)(a b c:Axis):c3 A b a c= -c3 A a b c:=by unfold c3;rw [alpha_first,beta_first];push_cast;ring
lemma c3_last(A:AData)(a b c:Axis):c3 A a c b= -c3 A a b c:=by unfold c3;rw [alpha_last,beta_last];push_cast;ring
lemma c3_cycle(A:AData)(a b c:Axis):c3 A c a b=c3 A a b c:=by rw [c3_first A a c b,c3_last A a b c,neg_neg]
lemma actual_sorted_read(A:AData)(a b c:Axis)(hab:a<b)(hbc:b<c):c3 A a b c=slotOmega A ({a,b,c}:Slot6):=by
 obtain ⟨R,S⟩:=actual_sorted_binding A a b c hab hbc
 unfold c3 slotOmega plus slotAlpha star6;rw [R,S];push_cast;ring
lemma actual_slot_chiral(A:AData)(S:Slot6)(h:S∈slots6):star6 (slotOmega A) S=I*slotOmega A S:=by
 calc _=2*star6 (plus (slotAlpha A)) S:=by unfold star6 slotOmega;ring
      _=_:=by rw [actual_plus_eigen (slotAlpha A) S (mem_filter.mp h).2];unfold slotOmega;ring
def slotPair(A B:Coeff):ℂ:=∑S∈slots6,A S*B S
set_option maxRecDepth 4000 in
lemma actual_star_sign_sq:∀S:Slot6,(sgn6 Sᶜ S)^2=1:=by decide
lemma actual_star_pair(A B:Coeff):slotPair (star6 A) (star6 B)=slotPair A B:=by
 unfold slotPair
 calc _=∑S∈slots6,A Sᶜ*B Sᶜ:=by
       apply sum_congr rfl;intro S _
       have H:(sgn6 Sᶜ S:ℂ)^2=1:=by exact_mod_cast actual_star_sign_sq S
       unfold star6
       calc _=(sgn6 Sᶜ S:ℂ)^2*(A Sᶜ*B Sᶜ):=by ring
            _=_:=by rw [H,one_mul]
      _=∑S∈slots6.map compEmb,A S*B S:=by rw [sum_map];rfl
      _=_:=by rw [actual_complements]
theorem actual_unbarred_ambient_zero(A B:AData):slotPair (slotOmega A) (slotOmega B)=0:=by
 have H:=actual_star_pair (slotOmega A) (slotOmega B)
 have E:slotPair (star6 (slotOmega A)) (star6 (slotOmega B))= -slotPair (slotOmega A) (slotOmega B):=by
  unfold slotPair;rw [←sum_neg_distrib];apply sum_congr rfl;intro S h
  rw [actual_slot_chiral A S h,actual_slot_chiral B S h]
  linear_combination (slotOmega A S*slotOmega B S)*Complex.I_sq
 rw [E] at H;linear_combination -H/2
abbrev Anchor:=Axis×(Axis×Axis)
def anchors:Finset Anchor:=univ.filter fun p=>p.2∈good p.1 p.1
def slotProd:Finset (Slot6×Fin 3):=slots6.product univ
def anchor(z:Slot6×Fin 3):Anchor:=
 let a:=ix6 z.1 0;let b:=ix6 z.1 1;let c:=ix6 z.1 2
 ![(a,(b,c)),(b,(a,c)),(c,(a,b))] z.2
set_option maxRecDepth 5000 in
lemma actual_slot_sort:∀S:Slot6,S∈slots6→ix6 S 0 < ix6 S 1 ∧ ix6 S 1 < ix6 S 2 ∧ ({ix6 S 0,ix6 S 1,ix6 S 2}:Slot6)=S:=by decide
set_option maxRecDepth 6000 in
lemma actual_anchor_image:slotProd.image anchor=anchors:=by decide
set_option maxRecDepth 6000 in
lemma actual_anchor_card:slotProd.card=anchors.card:=by decide
lemma actual_anchor_inj:Set.InjOn anchor slotProd:=by apply Finset.card_image_iff.mp;rw [actual_anchor_image,actual_anchor_card]
lemma actual_anchor_pair(A B:AData)(z:Slot6×Fin 3)(h:z∈slotProd):
 c3 A (anchor z).1 (anchor z).2.1 (anchor z).2.2*c3 B (anchor z).1 (anchor z).2.1 (anchor z).2.2=slotOmega A z.1*slotOmega B z.1:=by
 rcases z with ⟨S,n⟩
 have hs:S∈slots6:=(Finset.mem_product.mp h).1
 obtain ⟨H1,H2,E⟩:=actual_slot_sort S hs
 have R:=actual_sorted_read A _ _ _ H1 H2
 have V:=actual_sorted_read B _ _ _ H1 H2
 rw [E] at R V
 fin_cases n
 · change c3 A (ix6 S 0) (ix6 S 1) (ix6 S 2)*c3 B (ix6 S 0) (ix6 S 1) (ix6 S 2)=_;rw [R,V]
 · change c3 A (ix6 S 1) (ix6 S 0) (ix6 S 2)*c3 B (ix6 S 1) (ix6 S 0) (ix6 S 2)=_;rw [c3_first A,c3_first B,R,V];ring
 · change c3 A (ix6 S 2) (ix6 S 0) (ix6 S 1)*c3 B (ix6 S 2) (ix6 S 0) (ix6 S 1)=_;rw [c3_cycle A,c3_cycle B,R,V]
#print axioms actual_sorted_read
#print axioms actual_slot_chiral
#print axioms actual_star_pair
#print axioms actual_unbarred_ambient_zero
#print axioms actual_anchor_image
#print axioms actual_anchor_inj
#print axioms actual_anchor_pair
end AdS5CFT4.Moduli.ChiralHolomorphic
