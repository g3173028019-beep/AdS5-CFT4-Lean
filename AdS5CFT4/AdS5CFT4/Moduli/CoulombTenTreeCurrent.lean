import AdS5CFT4.Moduli.CoulombTenWard
/-! The amputated ordered current of the checked three-root
vertex. Genuine external nullness of the ten reduction
covectors and their transversality imply conservation against
the intermediate momentum. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge Finset
open scoped BigOperators

def summedMomentum(P Q:Cov10):ℝ:=dot10 (P+Q) (P+Q)
def sewCurrent(P Q u v:Cov10):Cov10:=
    dot10 u v • (P-Q)+dot10 (P+(2:ℝ) • Q) u • v-dot10 ((2:ℝ) • P+Q) v • u

theorem current_from_vertex(P Q u v w:Cov10):
    dot10 (sewCurrent P Q u v) w=cubeVertex P Q (-(P+Q)) u v w:=by
  unfold sewCurrent cubeVertex
  simp only [dot10_sub_left,dot10_add_left,dot10_smul_left,dot10_neg_left,dot10_symm w u]
  ring

theorem current_conserved(P Q u v:Cov10)(P0:dot10 P P=0)(Q0:dot10 Q Q=0)
    (Pu:dot10 P u=0)(Qv:dot10 Q v=0):
    dot10 (P+Q) (sewCurrent P Q u v)=0:=by
  unfold sewCurrent
  simp only [dot10_sub_left,dot10_sub_right,dot10_add_left,dot10_add_right,
    dot10_smul_left,dot10_smul_right,dot10_symm Q P,dot10_symm u P,dot10_symm v Q,P0,Q0,Pu,Qv]
  ring

theorem current_first_contract(P Q v:Cov10)(P0:dot10 P P=0)(Q0:dot10 Q Q=0)(Qv:dot10 Q v=0):
    sewCurrent P Q P v=summedMomentum P Q • v-dot10 P v • (P+Q):=by
  ext i
  unfold sewCurrent summedMomentum
  simp only [dot10_sub_left,dot10_add_left,dot10_add_right,dot10_smul_left,dot10_symm Q P,P0,Q0,Qv,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  ring

theorem current_second_contract(P Q u:Cov10)(P0:dot10 P P=0)(Q0:dot10 Q Q=0)(Pu:dot10 P u=0):
    sewCurrent P Q u Q=dot10 Q u • (P+Q)-summedMomentum P Q • u:=by
  ext i
  unfold sewCurrent summedMomentum
  simp only [dot10_sub_left,dot10_add_left,dot10_add_right,dot10_smul_left,dot10_symm Q P,
    dot10_symm u Q,P0,Q0,Pu,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  ring

theorem current_first_add(P Q u u' v:Cov10):
    sewCurrent P Q (u+u') v=sewCurrent P Q u v+sewCurrent P Q u' v:=by
  unfold sewCurrent
  simp only [dot10_add_left,dot10_add_right,smul_add,add_smul]
  abel

theorem current_first_smul(P Q u v:Cov10)(h:ℝ):
    sewCurrent P Q (h • u) v=h • sewCurrent P Q u v:=by
  unfold sewCurrent
  simp only [dot10_smul_left,dot10_smul_right,smul_add,smul_sub,smul_smul]
  module

theorem current_second_add(P Q u v v':Cov10):
    sewCurrent P Q u (v+v')=sewCurrent P Q u v+sewCurrent P Q u v':=by
  unfold sewCurrent
  simp only [dot10_add_left,dot10_add_right,smul_add,add_smul]
  abel

theorem current_second_smul(P Q u v:Cov10)(h:ℝ):
    sewCurrent P Q u (h • v)=h • sewCurrent P Q u v:=by
  unfold sewCurrent
  simp only [dot10_smul_left,dot10_smul_right,smul_add,smul_sub,smul_smul]
  module

#print axioms current_from_vertex
#print axioms current_conserved
#print axioms current_first_contract
#print axioms current_second_contract
end AdS5CFT4.Moduli.CoulombLongitudinal
