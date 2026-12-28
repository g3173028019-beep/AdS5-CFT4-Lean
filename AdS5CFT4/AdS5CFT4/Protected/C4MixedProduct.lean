import AdS5CFT4.Protected.IIBInternalProduct
/-! Pure RR C4 mixed exterior (two AdS indices, two sphere indices).
This is independent of the RR-shifted complex G3 sector. The
linear F5=dC4 has both (3,2) and (2,3) bidegrees, and the original
ten-dimensional self-dual Hodge pairs them with the opposite
sign in one row. Component conventions match the physical local
throat vol_S−vol_A; no mass is built in. For complex angular modes,
the real physical fluctuation is recovered from conjugate pairs. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.C4
open ThreeForm Finset Complex
open AdS5CFT4.Moduli.IIB
open scoped BigOperators
def potential(A W:Field):Field10:=productField 2 2 A W
def fieldStrength(A W:Field):Field10:=fun x I J=>
 productField 3 2 (d5 A) W x I J+productField 2 3 A (d5 W) x I J
theorem original_F5(A W:Field)(x:ProductChart)(I J:Slot)(hA:smoothAt A x.1)(hW:smoothAt W x.2):
 d10 (potential A W) x I J=fieldStrength A W x I J:=by
 by_cases P:I.card=3∧J.card=2
 · unfold potential
   rw [derivative_A 2 2 _ _ _ _ _ P.1 P.2 hA hW]
   unfold fieldStrength productField
   rw [if_pos P,if_neg (show ¬(I.card=2∧J.card=3) by omega),add_zero]
 by_cases Q:I.card=2∧J.card=3
 · unfold potential
   rw [derivative_S 2 2 _ _ _ _ _ Q.1 Q.2 hA hW]
   unfold fieldStrength productField;rw [if_neg P,if_pos Q];norm_num
 unfold potential
 rw [derivative_other 2 2 _ _ _ _ _ ⟨P,Q⟩]
 unfold fieldStrength productField;simp [P,Q]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem sign_32:∀I J:Slot,I.card=3→J.card=2→sign10 (join I J)=signA I*signS J:=by decide
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem sign_23:∀I J:Slot,I.card=2→J.card=3→sign10 (join I J)= -(signA I*signS J):=by decide
def originalStar(L:ℝ)(A W:Field):Field10:=fun x I J=>
 if I.card=2∧J.card=3 then rawStar (aScale L x.1) (sScale L x.2) 3 2 (d5 A x.1) (W x.2) I J
 else if I.card=3∧J.card=2 then rawStar (aScale L x.1) (sScale L x.2) 2 3 (A x.1) (d5 W x.2) I J else 0
def pairedStar(L:ℝ)(A W:Field):Field10:=fun x I J=>
 productField 2 3 (starFieldA L 3 (d5 A)) (starFieldS L 2 W) x I J-
 productField 3 2 (starFieldA L 2 A) (starFieldS L 3 (d5 W)) x I J
theorem original_star(L:ℝ)(A W:Field)(x:ProductChart)(I J:Slot):
 originalStar L A W x I J=pairedStar L A W x I J:=by
 have H(p q:ℕ):aScale L x.1^5*sScale L x.2^5/(((aScale L x.1)^2)^p*((sScale L x.2)^2)^q)=
   hScale (aScale L x.1) p*hScale (sScale L x.2) q:=by unfold hScale;ring
 by_cases P:I.card=2∧J.card=3
 · unfold originalStar pairedStar productField
   rw [if_pos P,if_pos P,if_neg (show ¬(I.card=3∧J.card=2) by omega),sub_zero]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_32 Iᶜ Jᶜ (by simp [card_compl,P.1]) (by simp [card_compl,P.2])];push_cast;ring
 by_cases Q:I.card=3∧J.card=2
 · unfold originalStar pairedStar productField
   rw [if_neg P,if_pos Q,if_neg P,if_pos Q,zero_sub]
   unfold starFieldA starFieldS rawStar starA starS
   rw [H,sign_23 Iᶜ Jᶜ (by simp [card_compl,Q.1]) (by simp [card_compl,Q.2])];push_cast;ring
 simp [originalStar,pairedStar,productField,P,Q]
theorem selfdual_rows(L:ℝ)(A W:Field)(x:ProductChart):
 (∀I J:Slot,fieldStrength A W x I J=originalStar L A W x I J)↔
 ((∀I J:Slot,I.card=3→J.card=2→d5 A x.1 I*W x.2 J=
  -(starFieldA L 2 A x.1 I*starFieldS L 3 (d5 W) x.2 J))∧
  (∀I J:Slot,I.card=2→J.card=3→A x.1 I*d5 W x.2 J=
   starFieldA L 3 (d5 A) x.1 I*starFieldS L 2 W x.2 J)):=by
 constructor
 · intro eqn
   constructor
   · intro I J hi hj
     have E:=eqn I J
     rw [original_star] at E
     unfold fieldStrength pairedStar productField at E
     simpa [hi,hj] using E
   · intro I J hi hj
     have E:=eqn I J
     rw [original_star] at E
     unfold fieldStrength pairedStar productField at E
     simpa [hi,hj] using E
 · intro ⟨P,Q⟩ I J
   rw [original_star]
   by_cases H:I.card=3∧J.card=2
   · simpa [fieldStrength,pairedStar,productField,H.1,H.2] using P I J H.1 H.2
   by_cases K:I.card=2∧J.card=3
   · simpa [fieldStrength,pairedStar,productField,K.1,K.2] using Q I J K.1 K.2
   simp [fieldStrength,pairedStar,productField,H,K]
end AdS5CFT4.Protected.KK.C4
#print axioms AdS5CFT4.Protected.KK.C4.original_F5
#print axioms AdS5CFT4.Protected.KK.C4.original_star
#print axioms AdS5CFT4.Protected.KK.C4.selfdual_rows
