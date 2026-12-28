import AdS5CFT4.SUSY.SU2HolomorphicTraceInvariantRead
import AdS5CFT4.SUSY.SU2HolomorphicGramRelation

/-! The orientation-square relation reduces products of any
number of trace words to monomials of six quadratic
Gram coordinates and at most one orientation factor.
The actual full degree is preserved in every retained term. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Matrix Finset
open scoped BigOperators Matrix

def invMultiply(t u:InvMonomial):List InvMonomial:=
  if t.orientation && u.orientation then
    [⟨t.coefficient*u.coefficient,t.grams++u.grams++[0,3,5],false⟩,
     ⟨2*t.coefficient*u.coefficient,t.grams++u.grams++[1,2,4],false⟩,
     ⟨-t.coefficient*u.coefficient,t.grams++u.grams++[0,4,4],false⟩,
     ⟨-t.coefficient*u.coefficient,t.grams++u.grams++[3,2,2],false⟩,
     ⟨-t.coefficient*u.coefficient,t.grams++u.grams++[5,1,1],false⟩]
  else [⟨t.coefficient*u.coefficient,t.grams++u.grams,t.orientation||u.orientation⟩]

lemma actual_inv_product(t u:InvMonomial):
    evalInvMon t*evalInvMon u=evalInvList (invMultiply t u):=by
  rcases t with ⟨a,g,v⟩
  rcases u with ⟨b,h,w⟩
  cases v <;>cases w <;>simp [invMultiply,evalInvMon,evalInvList,orientFactor,gramProd,
    List.map_append,List.prod_append,gramSix,map_mul,map_neg,map_ofNat] <;> 
    try ring
  have H:=gram_det_explicit
  linear_combination (C a*C b*(g.map gramSix).prod*(h.map gramSix).prod)*H

lemma inv_product_grade(t u v:InvMonomial)(H:v∈invMultiply t u):
    weightInvMon v=weightInvMon t+weightInvMon u:=by
  rcases t with ⟨a,g,T⟩
  rcases u with ⟨b,h,U⟩
  cases T <;>cases U <;>simp [invMultiply] at H
  all_goals
    first
    | (subst v; simp [weightInvMon]; omega)
    | (rcases H with rfl|rfl|rfl|rfl|rfl <;>simp [weightInvMon] <;>omega)

def invListMultiply(l r:List InvMonomial):List InvMonomial:=
  l.flatMap (fun t=>r.flatMap (invMultiply t))

lemma actual_inv_left(t:InvMonomial)(l:List InvMonomial):
    evalInvMon t*evalInvList l=evalInvList (l.flatMap (invMultiply t)):=by
  induction l with
  |nil=>simp [evalInvList]
  |cons x l ih=>
    simp only [evalInvList,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append,mul_add] at ih ⊢
    rw [actual_inv_product,ih]
    rfl

lemma actual_inv_lists(l r:List InvMonomial):
    evalInvList l*evalInvList r=evalInvList (invListMultiply l r):=by
  induction l with
  |nil=>simp [invListMultiply,evalInvList]
  |cons x l ih=>
    simp only [invListMultiply,evalInvList,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append,add_mul] at ih ⊢
    rw [←ih]
    have J:=actual_inv_left x r
    unfold evalInvList at J
    rw [J]

def actualMultiTrace(w:List (List (Fin 3))):Three:=(w.map (fun v=>(actualWord v).trace)).prod
def multiLength(w:List (List (Fin 3))):ℕ:=(w.map List.length).sum

def multiNormal:List (List (Fin 3))→List InvMonomial
  | [] => [⟨1,[],false⟩]
  | x::w => invListMultiply (traceNormal x) (multiNormal w)

theorem actual_multi_normal(w:List (List (Fin 3))):
    actualMultiTrace w=evalInvList (multiNormal w):=by
  induction w with
  |nil=>simp [actualMultiTrace,multiNormal,evalInvList,evalInvMon,gramProd,orientFactor]
  |cons x w ih=>
    change (actualWord x).trace*actualMultiTrace w=_
    rw [actual_trace_normal,ih,actual_inv_lists]
    rfl

theorem multi_normal_grade(w:List (List (Fin 3)))(u:InvMonomial)(H:u∈multiNormal w):
    weightInvMon u=multiLength w:=by
  induction w generalizing u with
  |nil=>
    simp [multiNormal] at H
    subst u
    rfl
  |cons x w ih=>
    rw [multiNormal,invListMultiply,List.mem_flatMap] at H
    obtain ⟨t,T,H⟩:=H
    rw [List.mem_flatMap] at H
    obtain ⟨v,V,U⟩:=H
    rw [inv_product_grade t v u U,trace_normal_grade x t T,ih v V]
    rfl

#print axioms actual_multi_normal
#print axioms multi_normal_grade
end AdS5CFT4.SUSY.SU2Holomorphic
