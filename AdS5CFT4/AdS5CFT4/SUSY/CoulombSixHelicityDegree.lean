import AdS5CFT4.SUSY.CoulombSixShift
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.BigOperators
/-! Literal angle/square bracket monomials in a local
six-photon helicity amplitude. Little-group exponent is
the number of left spinor occurrences minus the right.
With p extra pairs of derivatives, mass dimension requires
6+2p bracket factors. Hence a --++++ monomial has exactly
2+p angle factors; its holomorphic shift degree is ≤2+p. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombSix
open Finset Polynomial
open scoped Classical BigOperators

abbrev Pair:=Fin 6×Fin 6
def incidence (q:Pair) (i:Fin 6):ℤ:=(if q.1=i then 1 else 0)+(if q.2=i then 1 else 0)
def totalIncidence (w:List Pair) (i:Fin 6):ℤ:=(w.map fun q=>incidence q i).sum

lemma incidence_sum (q:Pair):∑i:Fin 6,incidence q i=2 := by
  simp [incidence,sum_add_distrib]
lemma total_incidence_sum (w:List Pair):
    ∑i:Fin 6,totalIncidence w i=2*(w.length:ℤ) := by
  induction w with
  | nil=>simp [totalIncidence]
  | cons q w IH=>
    simp only [totalIncidence,List.map_cons,List.sum_cons,sum_add_distrib]
    change (∑i:Fin 6,incidence q i)+(∑i:Fin 6,totalIncidence w i)=_
    rw [incidence_sum,IH,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring
def mhvWeight (i:Fin 6):ℤ:=if i=0∨i=1 then 2 else -2
lemma mhv_weight_sum:∑i:Fin 6,mhvWeight i = -4 := by
  norm_num [Fin.sum_univ_succ,mhvWeight]

structure LocalTerm where
  angles:List Pair
  squares:List Pair

def physicalTerm (p:ℕ) (t:LocalTerm):Prop:=
  t.angles.length+t.squares.length=6+2*p ∧
  ∀i,totalIncidence t.angles i-totalIncidence t.squares i=mhvWeight i

theorem actual_angle_budget (p:ℕ) (t:LocalTerm) (H:physicalTerm p t):
    t.angles.length=2+p := by
  have D:=congrArg (fun f:Fin 6→ℤ=>∑i:Fin 6,f i) (funext H.2)
  change (∑ i:Fin 6,(totalIncidence t.angles i-totalIncidence t.squares i))=(∑ i:Fin 6,mhvWeight i) at D
  rw [sum_sub_distrib,total_incidence_sum,total_incidence_sum,mhv_weight_sum] at D
  have E:=H.1
  omega

def anglePoly (u v:S) (ξ:Weyl) (q:Pair):Polynomial ℂ:=
  C (affineSlope u v ξ q.1 q.2)*X+C (bracket u q.1 q.2)
theorem anglePoly_eval (u v:S) (ξ:Weyl) (q:Pair) (z:ℂ):
    (anglePoly u v ξ q).eval z=bracket (shift u v ξ z) q.1 q.2:=by
  rw [angle_affine]
  simp [anglePoly]
  ring
lemma anglePoly_degree (u v:S) (ξ:Weyl) (q:Pair):(anglePoly u v ξ q).natDegree≤1:=
  natDegree_linear_le

def angleWord (u v:S) (ξ:Weyl) (w:List Pair):Polynomial ℂ:=(w.map (anglePoly u v ξ)).prod
lemma angleWord_degree (u v:S) (ξ:Weyl) (w:List Pair):
    (angleWord u v ξ w).natDegree≤w.length:=by
  induction w with
  | nil=>simp [angleWord]
  | cons q w IH =>
    change (anglePoly u v ξ q*angleWord u v ξ w).natDegree≤w.length+1
    have E:=natDegree_mul_le_of_le (anglePoly_degree u v ξ q) IH
    omega

def squareWord (v:S) (w:List Pair):ℂ:=(w.map fun q=>bracket v q.1 q.2).prod
def shiftedTerm (u v:S) (ξ:Weyl) (c:ℂ) (t:LocalTerm):Polynomial ℂ:=
  C (c*squareWord v t.squares)*angleWord u v ξ t.angles

theorem actual_shifted_term_degree (p:ℕ) (u v:S) (ξ:Weyl) (c:ℂ) (t:LocalTerm)
    (H:physicalTerm p t):(shiftedTerm u v ξ c t).natDegree≤2+p:=by
  have E:=natDegree_C_mul_le (c*squareWord v t.squares) (angleWord u v ξ t.angles)
  have D:=angleWord_degree u v ξ t.angles
  rw [actual_angle_budget p t H] at D
  exact E.trans D

def shiftedLocal {I:Type*} [Fintype I] (u v:S) (ξ:Weyl) (c:I→ℂ) (t:I→LocalTerm):Polynomial ℂ:=
  ∑i:I,shiftedTerm u v ξ (c i) (t i)

theorem exact_local_degree {I:Type*} [Fintype I] (p:ℕ) (u v:S) (ξ:Weyl) (c:I→ℂ) (t:I→LocalTerm)
    (H:∀i,physicalTerm p (t i)):(shiftedLocal u v ξ c t).natDegree≤2+p:=by
  unfold shiftedLocal
  exact natDegree_sum_le_of_forall_le _ _ (fun i _=>actual_shifted_term_degree p u v ξ _ _ (H i))

#print axioms actual_angle_budget
#print axioms anglePoly_eval
#print axioms exact_local_degree
end AdS5CFT4.SUSY.Ward.CoulombSix
