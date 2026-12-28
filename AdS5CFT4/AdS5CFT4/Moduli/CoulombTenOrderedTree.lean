import AdS5CFT4.Moduli.CoulombTenTreeCurrent
import AdS5CFT4.Moduli.CoulombTenQuartic
/-! Stripped tree amplitude in the selected directed color
ordering. Input: ordinary gauge-fixed tree propagator and
canonical color-ordered Feynman rules (relative exchange/contact
sign convention below). The local cubic and contact tensors
were independently evaluated from the original finite-color
matrix curvature square. No new all-orders LSZ theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal

def orderedTree(P Q R S u v w z:Cov10):ℝ:=
    dot10 (sewCurrent P Q u v) (sewCurrent R S w z)/summedMomentum P Q+
    dot10 (sewCurrent Q R v w) (sewCurrent S P z u)/summedMomentum Q R+
    orderedContact u v w z

theorem opp_summed(P Q R S:Cov10)(h:P+Q+R+S=0):P+Q= -(R+S):=by
  apply eq_neg_of_add_eq_zero_left
  simpa [add_assoc] using h

theorem opp_cross_summed(P Q R S:Cov10)(h:P+Q+R+S=0):S+P= -(Q+R):=by
  apply eq_neg_of_add_eq_zero_left
  simpa [add_assoc,add_left_comm,add_comm] using h

theorem first_exchange_contract(P Q R S v w z:Cov10)
    (cons:P+Q+R+S=0)(P0:dot10 P P=0)(Q0:dot10 Q Q=0)(R0:dot10 R R=0)(S0:dot10 S S=0)
    (Qv:dot10 Q v=0)(Rw:dot10 R w=0)(Sz:dot10 S z=0)(sn:summedMomentum P Q≠0):
    dot10 (sewCurrent P Q P v) (sewCurrent R S w z)/summedMomentum P Q=
      dot10 v (sewCurrent R S w z):=by
  rw [current_first_contract P Q v P0 Q0 Qv,dot10_sub_left,dot10_smul_left,dot10_smul_left,
    opp_summed P Q R S cons,dot10_neg_left,current_conserved R S w z R0 S0 Rw Sz]
  field_simp [sn] <;> ring

theorem crossed_denominator(P Q R S:Cov10)(cons:P+Q+R+S=0):
    summedMomentum S P=summedMomentum Q R:=by
  unfold summedMomentum
  rw [opp_cross_summed P Q R S cons,dot10_neg_left,dot10_neg_right,neg_neg]

theorem second_exchange_contract(P Q R S v w z:Cov10)
    (cons:P+Q+R+S=0)(P0:dot10 P P=0)(Q0:dot10 Q Q=0)(R0:dot10 R R=0)(S0:dot10 S S=0)
    (Qv:dot10 Q v=0)(Rw:dot10 R w=0)(Sz:dot10 S z=0)(tn:summedMomentum Q R≠0):
    dot10 (sewCurrent Q R v w) (sewCurrent S P z P)/summedMomentum Q R=
      -dot10 (sewCurrent Q R v w) z:=by
  rw [current_second_contract S P z S0 P0 Sz,dot10_sub_right,dot10_smul_right,dot10_smul_right,
    opp_cross_summed P Q R S cons,dot10_neg_right,dot10_symm (sewCurrent Q R v w) (Q+R),
    current_conserved Q R v w Q0 R0 Qv Rw,crossed_denominator P Q R S cons]
  field_simp [tn]
  <;>ring

/-- The contact term cancels exactly the two residual contracted
exchange currents, without any high-energy approximation. -/
theorem contact_cancels_currents(P Q R S v w z:Cov10)(cons:P+Q+R+S=0):
    dot10 v (sewCurrent R S w z)-dot10 (sewCurrent Q R v w) z+orderedContact P v w z=0:=by
  have h:P= -(Q+R+S):=eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using cons)
  subst P
  unfold sewCurrent orderedContact
  simp only [dot10_sub_left,dot10_sub_right,dot10_add_left,dot10_add_right,
    dot10_smul_left,dot10_smul_right,dot10_neg_left,dot10_neg_right,
    dot10_symm v R,dot10_symm v S,dot10_symm z R,dot10_symm z Q,dot10_symm z S,
    dot10_symm w Q,dot10_symm w R,dot10_symm w S,dot10_symm v w,dot10_symm z w,
    dot10_symm z v]
  ring

theorem actual_ordered_tree_Ward(P Q R S v w z:Cov10)
    (cons:P+Q+R+S=0)(P0:dot10 P P=0)(Q0:dot10 Q Q=0)(R0:dot10 R R=0)(S0:dot10 S S=0)
    (Qv:dot10 Q v=0)(Rw:dot10 R w=0)(Sz:dot10 S z=0)
    (sn:summedMomentum P Q≠0)(tn:summedMomentum Q R≠0):
    orderedTree P Q R S P v w z=0:=by
  unfold orderedTree
  rw [first_exchange_contract P Q R S v w z cons P0 Q0 R0 S0 Qv Rw Sz sn,
    second_exchange_contract P Q R S v w z cons P0 Q0 R0 S0 Qv Rw Sz tn]
  simpa only [sub_eq_add_neg] using contact_cancels_currents P Q R S v w z cons

theorem orderedTree_first_linear(P Q R S u u' v w z:Cov10):
    orderedTree P Q R S (u+u') v w z=
      orderedTree P Q R S u v w z+orderedTree P Q R S u' v w z:=by
  unfold orderedTree orderedContact
  simp only [current_first_add,current_second_add,dot10_add_left,dot10_add_right,add_div]
  ring

theorem orderedTree_first_smul(P Q R S u v w z:Cov10)(h:ℝ):
    orderedTree P Q R S (h • u) v w z=h*orderedTree P Q R S u v w z:=by
  unfold orderedTree orderedContact
  simp only [current_first_smul,current_second_smul,dot10_smul_left,dot10_smul_right]
  ring

#print axioms first_exchange_contract
#print axioms second_exchange_contract
#print axioms actual_ordered_tree_Ward
end AdS5CFT4.Moduli.CoulombLongitudinal
