import AdS5CFT4.Protected.IIBInternalProduct
/-! The third distinct complex IIB G3 potential sector: A₁(x)∧W₁(y).
Unlike the metric/five-form vectors, the two actual derivative
bidegrees (2,1),(1,2) each have nonzero external and internal degree,
so wedging either with the background electric or magnetic F5 is
identically zero. The true Hodge decomposition and its three
possible derivative rows are checked before reading a Proca equation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Complex AdS5CFT4.Moduli.IIB
open scoped BigOperators
def mixedG(A W:Field):Field10:=fun x I J=>
 productField 2 1 (d5 A) W x I J-productField 1 2 A (d5 W) x I J
theorem actual_potential(A W:Field)(x:ProductChart)(I J:Slot)(hA:smoothAt A x.1)(hW:smoothAt W x.2):
 d10 (productField 1 1 A W) x I J=mixedG A W x I J:=by
 by_cases P:I.card=2 ∧ J.card=1
 · rw [derivative_A 1 1 _ _ _ _ _ P.1 P.2 hA hW]
   unfold mixedG productField
   rw [if_pos P,if_neg (show ¬(I.card=1 ∧ J.card=2) by omega),sub_zero]
 by_cases Q:I.card=1 ∧ J.card=2
 · rw [derivative_S 1 1 _ _ _ _ _ Q.1 Q.2 hA hW]
   unfold mixedG productField;rw [if_neg P,if_pos Q];ring
 rw [derivative_other 1 1 _ _ _ _ _ ⟨P,Q⟩]
 unfold mixedG productField;simp [P,Q]
def originalStar(L:ℝ)(A W:Field):Field10:=fun x I J=>
 if I.card=3 ∧ J.card=4 then rawStar (aScale L x.1) (sScale L x.2) 2 1 (d5 A x.1) (W x.2) I J
 else if I.card=4 ∧ J.card=3 then -(rawStar (aScale L x.1) (sScale L x.2) 1 2 (A x.1) (d5 W x.2) I J) else 0
def starSplit(L:ℝ)(A W:Field):Field10:=fun x I J=>
 -productField 3 4 (starFieldA L 2 (d5 A)) (starFieldS L 1 W) x I J-
 productField 4 3 (starFieldA L 1 A) (starFieldS L 2 (d5 W)) x I J
theorem original_star(L:ℝ)(A W:Field)(x:ProductChart)(I J:Slot):originalStar L A W x I J=starSplit L A W x I J:=by
 have H(p q:ℕ):aScale L x.1^5*sScale L x.2^5/(((aScale L x.1)^2)^p*((sScale L x.2)^2)^q)=hScale (aScale L x.1) p*hScale (sScale L x.2) q:=by unfold hScale;ring
 by_cases P:I.card=3 ∧ J.card=4
 · unfold originalStar starSplit productField
   have N:¬(I.card=4 ∧ J.card=3):=by omega
   simp only [if_pos P,if_neg N,sub_zero]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_21 Iᶜ Jᶜ (by simp [card_compl,P.1]) (by simp [card_compl,P.2])];push_cast;ring
 by_cases Q:I.card=4 ∧ J.card=3
 · unfold originalStar starSplit productField
   simp only [if_neg P,if_pos Q,neg_zero,zero_sub]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_12 Iᶜ Jᶜ (by simp [card_compl,Q.1]) (by simp [card_compl,Q.2])];push_cast;ring
 simp [originalStar,starSplit,productField,P,Q]
lemma d10_neg_form(W:Field10)(x:ProductChart)(I J:Slot)(hW:smoothAt10 W x):
 d10 (fun y K M=> -W y K M) x I J= -d10 W x I J:=by
 have E:(fun y K M=> -W y K M)=(fun y K M=>(0:ℂ)-W y K M):=by funext y K M;simp
 rw [E,d10_sub _ _ _ _ _ (fun _ _=>differentiableAt_const _) hW]
 have Z:d10 (fun _ _ _=>(0:ℂ)) x I J=0:=by simp [d10,partialA,partialS]
 rw [Z,zero_sub]
lemma smooth_neg(W:Field10)(x:ProductChart)(hW:smoothAt10 W x):smoothAt10 (fun y I J=> -W y I J) x:=fun I J=>(hW I J).neg
theorem derivative_star_rows(L:ℝ)(A W:Field)(x:ProductChart)(I J:Slot)
 (hA:smoothAt (starFieldA L 2 (d5 A)) x.1)(hW:smoothAt (starFieldS L 1 W) x.2)
 (hB:smoothAt (starFieldA L 1 A) x.1)(hD:smoothAt (starFieldS L 2 (d5 W)) x.2):
 (I.card=4→J.card=4→d10 (originalStar L A W) x I J=
  -(d5 (starFieldA L 2 (d5 A)) x.1 I*starFieldS L 1 W x.2 J)-
   starFieldA L 1 A x.1 I*d5 (starFieldS L 2 (d5 W)) x.2 J)∧
 (I.card=3→J.card=5→d10 (originalStar L A W) x I J=
   starFieldA L 2 (d5 A) x.1 I*d5 (starFieldS L 1 W) x.2 J)∧
 (I.card=5→J.card=3→d10 (originalStar L A W) x I J=
  -(d5 (starFieldA L 1 A) x.1 I*starFieldS L 2 (d5 W) x.2 J)):=by
 have E:originalStar L A W=starSplit L A W:=by funext y K M;exact original_star L A W y K M
 rw [E];unfold starSplit
 have HA:=smooth_product 3 4 _ _ x hA hW
 have HB:=smooth_product 4 3 _ _ x hB hD
 rw [d10_sub _ _ _ _ _ (smooth_neg _ _ HA) HB,d10_neg_form _ _ _ _ HA]
 refine ⟨?_,?_,?_⟩
 · intro hi hj;rw [derivative_A 3 4 _ _ _ _ _ hi hj hA hW,derivative_S 4 3 _ _ _ _ _ hi hj hB hD];norm_num
 · intro hi hj;rw [derivative_S 3 4 _ _ _ _ _ hi hj hA hW,derivative_other 4 3 _ _ _ _ _ (by constructor <;>omega)];norm_num
 · intro hi hj;rw [derivative_other 3 4 _ _ _ _ _ (by constructor <;>omega),derivative_A 4 3 _ _ _ _ _ hi hj hB hD];norm_num
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma both_flux_overlap:∀I J:Slot,(I.card=2∧J.card=1)∨(I.card=1∧J.card=2)→
 rrWedgeSign RR.aSet (join I J)=0∧rrWedgeSign RR.sSet (join I J)=0:=by decide +kernel
/-- Both actual RR wedge signs vanish on every surviving mixed component.
This is the precise local reason for absence of the RR mass mixing. -/
theorem mixed_rr_zero(A W:Field)(x:ProductChart)(I J:Slot):
 (rrWedgeSign RR.aSet (join I J):ℂ)*mixedG A W x I J=0 ∧
 (rrWedgeSign RR.sSet (join I J):ℂ)*mixedG A W x I J=0:=by
 by_cases H:(I.card=2∧J.card=1)∨(I.card=1∧J.card=2)
 · obtain ⟨E,F⟩:=both_flux_overlap I J H; simp [E,F]
 · have A1:¬(I.card=2∧J.card=1):=fun h=>H (Or.inl h)
   have A2:¬(I.card=1∧J.card=2):=fun h=>H (Or.inr h)
   simp [mixedG,productField,A1,A2]
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.actual_potential
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.derivative_star_rows
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.mixed_rr_zero
