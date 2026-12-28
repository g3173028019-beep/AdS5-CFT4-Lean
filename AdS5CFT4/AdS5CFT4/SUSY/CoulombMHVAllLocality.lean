import AdS5CFT4.SUSY.CoulombMHVAllShift
/-! At arbitrary multiplicity, the local MHV angle degree budget
remains 2+p, independent of the number of positive helicities.
Combine the actual general three-leg momentum-preserving
deformation with the already verified polynomial divisor
criterion. All arguments over physical bracket polynomials. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombAll
open Finset Polynomial
open scoped BigOperators
variable {n:ℕ}
abbrev Pair (n:ℕ):=Fin n×Fin n
def incidence (q:Pair n)(i:Fin n):ℤ:=(if i=q.1 then 1 else 0)+(if i=q.2 then 1 else 0)
def totalIncidence (w:List (Pair n))(i:Fin n):ℤ:=(w.map fun q=>incidence q i).sum
lemma incidence_sum (q:Pair n):∑i:Fin n,incidence q i=2:=by
  simp [incidence,sum_add_distrib]
lemma total_incidence_sum (w:List (Pair n)):
    ∑i:Fin n,totalIncidence w i=2*(w.length:ℤ):=by
  induction w with
  | nil=>simp [totalIncidence]
  | cons q w IH=>
    simp only [totalIncidence,List.map_cons,List.sum_cons,sum_add_distrib]
    change (∑i:Fin n,incidence q i)+(∑i:Fin n,totalIncidence w i)=_
    rw [incidence_sum,IH,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

def weight (r s i:Fin n):ℤ:=(if i=r then 4 else 0)+(if i=s then 4 else 0)-2
theorem weight_actual (r s i:Fin n)(H:r≠s):
    weight r s i=if i=r∨i=s then 2 else -2:=by
  by_cases A:i=r
  · subst i;simp [weight,H]
  · by_cases B:i=s
    · subst i;simp [weight,A]
    · simp [weight,A,B]
lemma weight_sum (r s:Fin n):∑i:Fin n,weight r s i=8-2*(n:ℤ):=by
  simp [weight,sum_sub_distrib,sum_add_distrib]
  ring
structure LocalTerm (n:ℕ) where
  angles:List (Pair n)
  squares:List (Pair n)
def physicalTerm (p:ℕ)(r s:Fin n)(t:LocalTerm n):Prop:=
  t.angles.length+t.squares.length=n+2*p ∧
    ∀i,totalIncidence t.angles i-totalIncidence t.squares i=weight r s i

theorem actual_angle_budget (p:ℕ)(r s:Fin n)(t:LocalTerm n)(H:physicalTerm p r s t):
    t.angles.length=2+p:=by
  have E:=H.1
  have D:=congrArg (fun f:Fin n→ℤ=>∑i:Fin n,f i) (funext H.2)
  change (∑i:Fin n,(totalIncidence t.angles i-totalIncidence t.squares i))=(∑i:Fin n,weight r s i) at D
  rw [sum_sub_distrib,total_incidence_sum,total_incidence_sum,weight_sum] at D
  omega

def anglePoly (u v:S n)(r s t:Fin n)(ξ:Weyl)(q:Pair n):Polynomial ℂ:=
  C (slope u v r s t ξ q.1 q.2)*X+C (bracket u q.1 q.2)
theorem anglePoly_eval (u v:S n)(r s t:Fin n)(ξ:Weyl)(q:Pair n)(z:ℂ):
    (anglePoly u v r s t ξ q).eval z=bracket (shift u v r s t ξ z) q.1 q.2:=by
  rw [angle_affine]
  simp [anglePoly]
  ring
def angleWord (u v:S n)(r s t:Fin n)(ξ:Weyl)(w:List (Pair n)):Polynomial ℂ:=
    (w.map (anglePoly u v r s t ξ)).prod
lemma angleWord_degree (u v:S n)(r s t:Fin n)(ξ:Weyl)(w:List (Pair n)):
    (angleWord u v r s t ξ w).natDegree≤w.length:=by
  induction w with
  | nil=>simp [angleWord]
  | cons q w IH=>
    change (anglePoly u v r s t ξ q*angleWord u v r s t ξ w).natDegree≤w.length+1
    have E:=natDegree_mul_le_of_le
      (show (anglePoly u v r s t ξ q).natDegree≤1 from natDegree_linear_le) IH
    omega

def physicalWord (u v:S n)(t:LocalTerm n):ℂ:=
  (t.angles.map (fun q=>bracket u q.1 q.2)).prod *
    (t.squares.map (fun q=>bracket v q.1 q.2)).prod
def shiftedTerm (u v:S n)(r s t:Fin n)(ξ:Weyl)(c:ℂ)(w:LocalTerm n):Polynomial ℂ:=
  C (c*(w.squares.map (fun q=>bracket v q.1 q.2)).prod)*angleWord u v r s t ξ w.angles

theorem angleWord_eval (u v:S n)(r s t:Fin n)(ξ:Weyl)(w:List (Pair n))(z:ℂ):
    (angleWord u v r s t ξ w).eval z=(w.map (fun q=>bracket (shift u v r s t ξ z) q.1 q.2)).prod :=by
  induction w with
  | nil=>simp [angleWord]
  | cons q w IH=>
    change (anglePoly u v r s t ξ q*angleWord u v r s t ξ w).eval z=
      bracket (shift u v r s t ξ z) q.1 q.2*(w.map (fun q=>bracket (shift u v r s t ξ z) q.1 q.2)).prod
    rw [eval_mul,anglePoly_eval,IH]

def shiftedLocal {I:Type*}[Fintype I](u v:S n)(r s t:Fin n)(ξ:Weyl)
    (c:I→ℂ)(w:I→LocalTerm n):Polynomial ℂ:=
  ∑i:I,shiftedTerm u v r s t ξ (c i) (w i)
theorem actual_local_eval {I:Type*}[Fintype I](u v:S n)(r s t:Fin n)(ξ:Weyl)
    (c:I→ℂ)(w:I→LocalTerm n)(z:ℂ):
    (shiftedLocal u v r s t ξ c w).eval z=∑i:I,c i*physicalWord (shift u v r s t ξ z) v (w i):=by
  simp only [shiftedLocal,eval_finsetSum,shiftedTerm,eval_mul,eval_C,angleWord_eval,physicalWord]
  apply sum_congr rfl
  intro i _
  ring
theorem local_degree {I:Type*}[Fintype I](p:ℕ)(u v:S n)(r s t:Fin n)(ξ:Weyl)
    (c:I→ℂ)(w:I→LocalTerm n)(H:∀i,physicalTerm p r s (w i)):
    (shiftedLocal u v r s t ξ c w).natDegree≤2+p:=by
  unfold shiftedLocal
  apply natDegree_sum_le_of_forall_le
  intro i _
  unfold shiftedTerm
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [←actual_angle_budget p r s (w i) (H i)]
  exact angleWord_degree _ _ _ _ _ _ _

#print axioms actual_angle_budget
#print axioms actual_local_eval
#print axioms local_degree
end AdS5CFT4.SUSY.Ward.CoulombAll
