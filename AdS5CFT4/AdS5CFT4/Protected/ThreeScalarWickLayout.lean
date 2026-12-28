import AdS5CFT4.Protected.FlavorWickWords
import AdS5CFT4.Protected.ThreeScalarCartanRank

/-! The five determinant terms as literal six-slot holomorphic
words, with the three matrix coordinate flavors held distinct.
Only two occurrences of each flavor are present. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Finset MeasureTheory
open scoped Classical ComplexConjugate

def flavor : Fin 6→Fin 3 := ![0,0,1,1,2,2]
def layout : Fin 5→Fin 6→Fin 3 := ![
 ![0,0,1,1,2,2], ![0,2,0,1,1,2], ![0,0,1,2,1,2],
 ![1,2,0,0,1,2], ![1,2,1,2,0,0]]
def coeff : Fin 5→ℂ := ![1,2,-1,-1,-1]

def rep : Fin 5→Fin 3→Fin 6 := ![![0,2,4],![0,3,1],![0,2,3],![2,0,1],![4,0,1]]
def other : Fin 5→Fin 3→Fin 6 := ![![1,3,5],![2,4,5],![1,4,5],![3,4,5],![5,2,3]]

def paired (p:Fin 5):(Fin 3×Bool)≃Fin 6 where
 toFun s:=if s.2 then other p s.1 else rep p s.1
 invFun i:=(layout p i,decide (other p (layout p i)=i))
 left_inv:=by rintro ⟨e,b⟩; fin_cases p <;> fin_cases e <;> cases b <;> decide
 right_inv:=by intro i;fin_cases p <;> fin_cases i <;> decide

lemma pair_layout(p:Fin 5)(s:Fin 3×Bool):layout p (paired p s)=s.1:=by
 rcases s with ⟨e,b⟩;fin_cases p <;>fin_cases e <;>cases b <;>decide

def label{d:ℕ}(p:Fin 5)(u:Fin 3→Fin d)(i:Fin 6):Fin 3×Fin d:=(flavor i,u (layout p i))
def term{d:ℕ}(p:Fin 5)(x:Fin 3×Fin d→ℂ):ℂ:=∑u:Fin 3→Fin d,∏i:Fin 6,x (label p u i)
def poly(d:ℕ)(x:Fin 3×Fin d→ℂ):ℂ:=∑p:Fin 5,coeff p * term p x

lemma term_factor{d:ℕ}(p:Fin 5)(x:Fin 3×Fin d→ℂ):
 term p x=∏e:Fin 3,∑a:Fin d,x (flavor (rep p e),a)*x (flavor (other p e),a):=by
 unfold term
 simp_rw [←(paired p).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, label, pair_layout]
 change (∑u:Fin 3→Fin d,∏e:Fin 3,x (flavor (other p e),u e)*x (flavor (rep p e),u e))=_
 rw [Fintype.prod_sum]
 apply sum_congr rfl
 intro u _
 apply prod_congr rfl
 intro e _
 exact mul_comm _ _

theorem actual_determinant_polynomial(d:ℕ)(x:Fin 3×Fin d→ℂ):
 poly d x=detGram d (fun i a=>x (i,a)):=by
 simp_rw [poly,term_factor,detGram,Matrix.det_fin_three]
 rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_two]
 simp [Fin.prod_univ_three, gram, coeff, flavor, rep, other, mul_comm]
 ring

#print axioms actual_determinant_polynomial
end AdS5CFT4.Protected.ThreeScalarGram
