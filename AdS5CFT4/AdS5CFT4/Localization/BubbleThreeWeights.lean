import AdS5CFT4.Localization.BubbleThreeTangent
/-! Actual tangent character of all three fixed gauge orbits. The
compensators follow from the nonzero seed entries. The tangent
quotient coordinate map intertwines the original torus action with
two computed weights at each seed. In the physical ε→2π specialization
these agree as unordered pairs. -/
open Finset Complex
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BubbleThree

def gaugeComp(k:Fin 3)(t c:ℂ):ℂ × ℂ:=
  match k with
  | 0 =>(c/t,1/(t*c))
  | 1 =>(c/t,c/t^2)
  | 2 =>(1/(t^2*c),1/(t*c))
def weights(k:Fin 3)(t c:ℂ):ℂ × ℂ:=
  match k with
  | 0 =>(t/c^2,t*c^2)
  | 1 =>(c^2/t,t^3/c^2)
  | 2 =>(1/(t*c^2),t^3*c^2)
theorem actual_compensator(k:Fin 3)(t c:ℂ)(T:t≠0)(C:c≠0):
    act t c (gaugeComp k t c).1 (gaugeComp k t c).2 (seed k)=seed k:=by
  fin_cases k <;>apply data_ext <;>simp [act,gaugeComp,seed] <;>field_simp [T,C] <;>simp <;>ring
theorem actual_quotient_weights(k:Fin 3)(t c:ℂ)(T:t≠0)(C:c≠0)(v:Data):
    coords k (act t c (gaugeComp k t c).1 (gaugeComp k t c).2 v)=
      ((weights k t c).1*(coords k v).1,(weights k t c).2*(coords k v).2):=by
  fin_cases k <;>apply Prod.ext <;>simp [act,gaugeComp,coords,weights] <;>field_simp [T,C] <;>simp <;>ring
theorem symplectic_product(k:Fin 3)(t c:ℂ)(T:t≠0)(C:c≠0):
    (weights k t c).1*(weights k t c).2=t^2:=by
  fin_cases k <;>simp [weights] <;>field_simp [T,C]

def genusFactor(w u:ℂ):ℂ:=(1-u*w)/(1-w)
def χ(t c u:ℂ):ℂ:=∑k:Fin 3,genusFactor (weights k t c).1 u*genusFactor (weights k t c).2 u
theorem physical_weights(c:ℂ):
    weights 0 (-1) c=(-1/c^2,-c^2) ∧
    weights 1 (-1) c=(-c^2,-1/c^2) ∧
    weights 2 (-1) c=(-1/c^2,-c^2):=by
  simp [weights] <;>ring <;>simp
theorem physical_index(c u:ℂ):
    χ (-1) c u=3*genusFactor (-1/c^2) u*genusFactor (-c^2) u:=by
  have E:=physical_weights c
  unfold χ
  rw [Fin.sum_univ_three,E.1,E.2.1,E.2.2]
  simp
  ring
theorem physical_denominators(r:ℝ)(R:0<r):
    (1:ℂ)-(-1/(r:ℂ)^2)≠0 ∧ (1:ℂ)-(-(r:ℂ)^2)≠0:=by
  have P:0<1+1/r^2:=by positivity
  have Q:0<1+r^2:=by positivity
  constructor
  · exact_mod_cast (show 1-(-1/r^2)≠0 by rw [neg_div,sub_neg_eq_add];exact P.ne')
  · exact_mod_cast (show 1-(-r^2)≠0 by rw [sub_neg_eq_add];exact Q.ne')
theorem massless_index(r:ℝ)(R:0<r):χ (-1) (r:ℂ) 1=3:=by
  rw [physical_index]
  have D:=physical_denominators r R
  unfold genusFactor
  simp only [one_mul,div_self D.1,div_self D.2,mul_one]
#print axioms actual_quotient_weights
#print axioms physical_index
#print axioms massless_index
end AdS5CFT4.Localization.BubbleThree
