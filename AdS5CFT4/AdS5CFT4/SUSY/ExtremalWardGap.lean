import AdS5CFT4.SUSY.ExtremalWardGraph
import AdS5CFT4.SUSY.MixedWardRootDictionary
/-! Arbitrary external weight four-point Ward extremality gap.
Each term is a literal physical pair-contraction monomial; the
normalized graph polynomial in the two actual R roots has separate
degrees ≤ the *extremality*, not the largest charge. Equal four
twisted Ward restrictions imply equality when E=0 or 1.
The quantum twisted data are external inputs; no assertion that
their coupling dependence is proved here. -/
noncomputable section
open Polynomial BigOperators
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.ExtremalWard
open MixedWard
variable {K:Type*}[Field K]{I:Type*}[Fintype I]
def graphPoly(e:I→Edges)(c:I→K):K[X][Y]:=
 ∑i:I,CC (c i)*sigPoly^(e i).e13*tauPoly^(e i).e23
theorem actual_graph_eval(e:I→Edges)(c:I→K)(a b:K):
 (graphPoly e c).evalEval a b=
 ∑i:I,c i*(a*b)^(e i).e13*((1-a)*(1-b))^(e i).e23:=by
 simp only [graphPoly,evalEval_finsetSum,evalEval_mul,evalEval_CC,evalEval_pow,sig_eval,tau_eval]
lemma graph_sym(e:I→Edges)(c:I→K):
 Bivariate.swap (graphPoly e c)=graphPoly e c:=by
 unfold graphPoly
 simp [map_sum,map_mul,map_pow,Bivariate.swap_C_C,sig_sym,tau_sym]
theorem graph_degree(e:I→Edges)(c:I→K)(p:Weights)(E:ℕ)(h:deficit p E)
 (H:∀i,Balanced4 (e i) p):bidegLE (graphPoly e c) E:=by
 have D:(graphPoly e c).natDegree≤E:=by
  unfold graphPoly
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have A:((sigPoly:K[X][Y])^(e i).e13).natDegree≤(e i).e13:=by
   simpa using natDegree_pow_le_of_le (e i).e13 (sig_degree (K:=K))
  have B:((tauPoly:K[X][Y])^(e i).e23).natDegree≤(e i).e23:=by
   simpa using natDegree_pow_le_of_le (e i).e23 (tau_degree (K:=K))
  have C:((CC (c i):K[X][Y])*sigPoly^(e i).e13).natDegree≤(e i).e13:=
   natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact A)
  exact natDegree_mul_le.trans ((add_le_add C B).trans (actual_degree_bound (H i) h))
 exact ⟨D,by rw [graph_sym];exact D⟩
/-- Any physical polynomial with the actual low-degree bound and
zero four twisted restrictions has no dynamical correction. -/
theorem ward_gap {P:K[X][Y]}{r s:K}(ne:r≠s)(H:FourZeros P r s)(D:P.natDegree<2):P=0:=by
 obtain ⟨Q,E,_⟩:=four_factor ne H
 by_cases hq:Q=0
 · rw [E,hq,mul_zero]
 · have T:P.natDegree=2+Q.natDegree:=by rw [E,natDegree_mul (wardProduct_ne r s) hq,wardProduct_degree]
   omega
theorem exact_extremal_next [Infinite K](e:I→Edges)(c d:I→K)(p:Weights)(E:ℕ)(h:deficit p E)
 (H:∀i,Balanced4 (e i) p)(he:E<2){r s:K}(ne:r≠s)
 (T:∀x:K,(graphPoly e c).evalEval x r=(graphPoly e d).evalEval x r∧
  (graphPoly e c).evalEval x s=(graphPoly e d).evalEval x s∧
  (graphPoly e c).evalEval r x=(graphPoly e d).evalEval r x∧
  (graphPoly e c).evalEval s x=(graphPoly e d).evalEval s x):
 graphPoly e c=graphPoly e d:=by
 apply sub_eq_zero.mp
 apply ward_gap ne
 · apply pointwise_four
   intro x
   simp only [evalEval_sub,sub_eq_zero]
   exact T x
 · exact (natDegree_sub_le _ _).trans_lt (lt_of_le_of_lt
     (max_le (graph_degree e c p E h H).1 (graph_degree e d p E h H).1) he)
/-- For any actual charges the same Ward difference quotient has
degree drop two if E≥2; no assumption of a regular polynomial
quotient after factorization is used. -/
theorem arbitrary_extremality_factor [Infinite K](e:I→Edges)(c:I→K)(p:Weights)(E:ℕ)
 (h:deficit p E)(H:∀i,Balanced4 (e i) p)(he:2≤E){r s:K}(ne:r≠s)
 (T:∀x:K,(graphPoly e c).evalEval x r=0∧(graphPoly e c).evalEval x s=0∧
  (graphPoly e c).evalEval r x=0∧(graphPoly e c).evalEval s x=0):
 ∃! Q:K[X][Y],graphPoly e c=wardProduct r s*Q∧bidegLE Q (E-2)∧Bivariate.swap Q=Q:=by
 obtain ⟨Q,F,U⟩:=four_factor ne (pointwise_four _ _ _ T)
 refine ⟨Q,⟨F,quotient_bideg he F (graph_degree e c p E h H),quotient_symmetric F (graph_sym e c)⟩,?_⟩
 intro Q' Qh
 exact U Q' Qh.1
theorem exact_two_deficit [Infinite K](e:I→Edges)(c:I→K)(p:Weights)
 (h:deficit p 2)(H:∀i,Balanced4 (e i) p){r s:K}(ne:r≠s)
 (T:∀x:K,(graphPoly e c).evalEval x r=0∧(graphPoly e c).evalEval x s=0∧
  (graphPoly e c).evalEval r x=0∧(graphPoly e c).evalEval s x=0):
 ∃k:K,graphPoly e c=wardProduct r s*CC k:=by
 obtain ⟨Q,F,_⟩:=arbitrary_extremality_factor e c p 2 h H (by norm_num) ne T
 obtain ⟨k,hk⟩:=quotient_degree_two F.1 (graph_degree e c p 2 h H)
 exact ⟨k,hk ▸ F.1⟩
#print axioms actual_graph_eval
#print axioms graph_degree
#print axioms exact_extremal_next
#print axioms arbitrary_extremality_factor
#print axioms exact_two_deficit
end AdS5CFT4.SUSY.ExtremalWard
