import AdS5CFT4.Protected.IIBThreeFormProduct
/-! The second, distinct complex IIB three-form sector: internal
two-form ω on S⁵ times an AdS5 scalar φ. The true product exterior
derivative has bidegrees (1,2),(0,3). The curved ten-dimensional
Hodge and RR electric five-form give a different mass polynomial
from the external AdS two-form sector. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm
open Finset Complex
open AdS5CFT4.Moduli.IIB
open scoped BigOperators
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem sign_12 : ∀I J:Slot,I.card=1→J.card=2→sign10 (join I J)=signA I*signS J:=by decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem sign_03 : ∀I J:Slot,I.card=0→J.card=3→sign10 (join I J)= -(signA I*signS J):=by decide
set_option maxRecDepth 6000 in
theorem sign_s_square : ∀I:Slot,I.card=3→signS Iᶜ*signS I=1:=by decide
theorem sphere_star_square{b:ℝ}(hb:b≠0)(C:Coeff)(I:Slot)(h:I.card=3):
 starS b 2 (starS b 3 C) I=C I:=by
 unfold starS hScale
 rw [compl_compl]
 have H:((signS Iᶜ:ℂ)*(signS I:ℂ))=1:=by exact_mod_cast (sign_s_square I h)
 push_cast
 field_simp [hb]
 linear_combination C I*H
def scalarForm(phi:Chart→ℂ):Field:=yField phi
def internalG(phi:Chart→ℂ)(W:Field):Field10:=fun x I J=>
 productField 1 2 (d5 (scalarForm phi)) W x I J+productField 0 3 (scalarForm phi) (d5 W) x I J
theorem internal_potential(phi:Chart→ℂ)(W:Field)(x:ProductChart)(I J:Slot)
 (hφ:DifferentiableAt ℝ phi x.1)(hW:smoothAt W x.2):
 d10 (productField 0 2 (scalarForm phi) W) x I J=internalG phi W x I J:=by
 have h:smoothAt (scalarForm phi) x.1:=fun _=>hφ
 by_cases A:I.card=1 ∧ J.card=2
 · rw [derivative_A 0 2 _ _ _ _ _ A.1 A.2 h hW]
   have N:¬(I.card=0 ∧ J.card=3):=by omega
   unfold internalG productField;rw [if_pos A,if_neg N,add_zero]
 by_cases S:I.card=0 ∧ J.card=3
 · rw [derivative_S 0 2 _ _ _ _ _ S.1 S.2 h hW]
   unfold internalG productField;rw [if_neg A,if_pos S,zero_add];norm_num
 rw [derivative_other 0 2 _ _ _ _ _ ⟨A,S⟩]
 unfold internalG productField;rw [if_neg A,if_neg S,add_zero]
def internalStar(L:ℝ)(phi:Chart→ℂ)(W:Field):Field10:=fun x I J=>
 if I.card=4 ∧ J.card=3 then
 rawStar (aScale L x.1) (sScale L x.2) 1 2 (d5 (scalarForm phi) x.1) (W x.2) I J
 else if I.card=5 ∧ J.card=2 then
 rawStar (aScale L x.1) (sScale L x.2) 0 3 (scalarForm phi x.1) (d5 W x.2) I J
 else 0
def internalStarSplit(L:ℝ)(phi:Chart→ℂ)(W:Field):Field10:=fun x I J=>
 productField 4 3 (starFieldA L 1 (d5 (scalarForm phi))) (starFieldS L 2 W) x I J-
 productField 5 2 (starFieldA L 0 (scalarForm phi)) (starFieldS L 3 (d5 W)) x I J
theorem internal_star_read(L:ℝ)(phi:Chart→ℂ)(W:Field)(x:ProductChart)(I J:Slot):
 internalStar L phi W x I J=internalStarSplit L phi W x I J:=by
 have H(p q:ℕ):aScale L x.1^5*sScale L x.2^5/(((aScale L x.1)^2)^p*((sScale L x.2)^2)^q)=
   hScale (aScale L x.1) p*hScale (sScale L x.2) q:=by
    unfold hScale;ring
 by_cases A:I.card=4 ∧ J.card=3
 · unfold internalStar internalStarSplit productField
   rw [if_pos A,if_pos A,if_neg (show ¬(I.card=5 ∧ J.card=2) by omega),sub_zero]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_12 Iᶜ Jᶜ (by simp [card_compl,A.1]) (by simp [card_compl,A.2])]
   push_cast;ring
 by_cases S:I.card=5 ∧ J.card=2
 · unfold internalStar internalStarSplit productField
   rw [if_neg A,if_pos S,if_neg A,if_pos S,zero_sub]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_03 Iᶜ Jᶜ (by simp [card_compl,S.1]) (by simp [card_compl,S.2])]
   push_cast;ring
 simp [internalStar,internalStarSplit,productField,A,S]
theorem differentiated_internal_star(L:ℝ)(phi:Chart→ℂ)(W:Field)(x:ProductChart)
 (hAD:smoothAt (starFieldA L 1 (d5 (scalarForm phi))) x.1)
 (hAS:smoothAt (starFieldA L 0 (scalarForm phi)) x.1)
 (hSW:smoothAt (starFieldS L 2 W) x.2)
 (hSD:smoothAt (starFieldS L 3 (d5 W)) x.2)(I J:Slot):
 (I.card=5→J.card=3→d10 (internalStar L phi W) x I J=
    d5 (starFieldA L 1 (d5 (scalarForm phi))) x.1 I*starFieldS L 2 W x.2 J+
    starFieldA L 0 (scalarForm phi) x.1 I*d5 (starFieldS L 3 (d5 W)) x.2 J) ∧
 (I.card=4→J.card=4→d10 (internalStar L phi W) x I J=
    starFieldA L 1 (d5 (scalarForm phi)) x.1 I*d5 (starFieldS L 2 W) x.2 J):=by
 have E:internalStar L phi W=internalStarSplit L phi W:=by funext y K M;exact internal_star_read L phi W y K M
 rw [E];unfold internalStarSplit
 rw [d10_sub _ _ _ _ _ (smooth_product 4 3 _ _ _ hAD hSW) (smooth_product 5 2 _ _ _ hAS hSD)]
 constructor
 · intro hi hj
   rw [derivative_A 4 3 _ _ _ _ _ hi hj hAD hSW,derivative_S 5 2 _ _ _ _ _ hi hj hAS hSD]
   norm_num
 · intro hi hj
   rw [derivative_S 4 3 _ _ _ _ _ hi hj hAD hSW,derivative_other 5 2 _ _ _ _ _ (by constructor <;>omega)]
   norm_num
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem electric_overlap : ∀I J:Slot,I.card=1→J.card=2→ rrWedgeSign RR.aSet (join I J)=0:=by decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem magnetic_overlap : ∀I J:Slot,(I.card=1 ∧ J.card=2)∨(I.card=0 ∧ J.card=3)→ rrWedgeSign RR.sSet (join I J)=0:=by decide
set_option maxRecDepth 6000 in
theorem electric_survives : ∀J:Slot,J.card=3→ rrWedgeSign RR.aSet (join ∅ J)=1:=by decide
def rrElectricWedge(L:ℝ)(phi:Chart→ℂ)(W:Field)(x:ProductChart)(J:Slot):ℂ:=
 -(4/L:ℝ)*((aScale L x.1)^5:ℝ)*(rrWedgeSign RR.aSet (join ∅ J):ℂ)*phi x.1*d5 W x.2 J
theorem electric_read(L:ℝ)(phi:Chart→ℂ)(W:Field)(x:ProductChart)(J:Slot)(hj:J.card=3):
 rrElectricWedge L phi W x J= -(4/L:ℝ)*((aScale L x.1)^5:ℝ)*phi x.1*d5 W x.2 J:=by
 unfold rrElectricWedge;rw [electric_survives J hj];push_cast;ring
end AdS5CFT4.Protected.KK.ThreeForm
#print axioms AdS5CFT4.Protected.KK.ThreeForm.internal_potential
#print axioms AdS5CFT4.Protected.KK.ThreeForm.differentiated_internal_star
#print axioms AdS5CFT4.Protected.KK.ThreeForm.electric_read
