import AdS5CFT4.SUSY.ExtremalWardCoefficient
/-! The first allowed interacting R polynomial, E=2, is sharp:
when all three light charges are at least two, its six terms
are genuine contraction graphs for the arbitrary actual weights.
There is no extra assumption of equal external weights. -/
noncomputable section
open Polynomial BigOperators
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.ExtremalWard
open MixedWard
def idx:Fin 6→ℕ:= ![0,1,0,2,1,0]
def jdx:Fin 6→ℕ:= ![0,0,1,0,1,2]
def twoEdges(p:Weights)(k:Fin 6):Edges:=make4 p 2 (idx k) (jdx k)
def twoCoeff(z w:ℂ):Fin 6→ℂ:=
 let A:=z+w
 let B:=z*w
 ![1-A+B,-A+A^2-A*B,A-2*B,B-A*B+B^2,-2*B+A*B,B]
theorem two_allowed(p:Weights)(h:deficit p 2)(h1:2≤p.p1)(h2:2≤p.p2)(h3:2≤p.p3):
 ∀k,Balanced4 (twoEdges p k) p:=by
 intro k
 apply make4_balanced h
 apply (full_triangle p 2 (idx k) (jdx k) h1 h2 h3).mpr
 fin_cases k <;> decide
theorem exact_prefactor(p:Weights)(z w a b:ℂ):
 (graphPoly (twoEdges p) (twoCoeff z w)).evalEval a b=
 (1-z*a)*(1-w*a)*(1-z*b)*(1-w*b):=by
 rw [actual_graph_eval]
 simp [twoEdges,make4,twoCoeff,idx,jdx,Fin.sum_univ_succ]
 ring
theorem sharp_two(p:Weights)(h:deficit p 2)(h1:2≤p.p1)(h2:2≤p.p2)(h3:2≤p.p3)
 {z w:ℂ}(hz:z≠0)(hw:w≠0):
 let P:=graphPoly (twoEdges p) (twoCoeff z w)
 (∀k,Balanced4 (twoEdges p k) p) ∧ P≠0 ∧
 (∀a:ℂ,P.evalEval a z⁻¹=0∧P.evalEval a w⁻¹=0∧
  P.evalEval z⁻¹ a=0∧P.evalEval w⁻¹ a=0):=by
 dsimp only
 refine ⟨two_allowed p h h1 h2 h3,?_,?_⟩
 · intro H
   have Z:=exact_prefactor p z w 0 0
   simp [H] at Z
 · intro a
   simp [exact_prefactor,hz,hw]
/-- All separated physical contraction coefficients are fixed for
E<2 by the four Ward loci, provided the two actual polynomials use
the same set of independent graphs. No division by a vanishing
physical pair contraction is needed in the conclusion. -/
theorem global_small{I:Type*}[Fintype I](e:I→Edges)(c d:I→ℂ)(p:Weights)(E:ℕ)
 (h:deficit p E)(H:∀i,Balanced4 (e i) p)(hi:Function.Injective e)(he:E<2){r s:ℂ}(ne:r≠s)
 (T:∀x:ℂ,(graphPoly e c).evalEval x r=(graphPoly e d).evalEval x r∧
  (graphPoly e c).evalEval x s=(graphPoly e d).evalEval x s∧
  (graphPoly e c).evalEval r x=(graphPoly e d).evalEval r x∧
  (graphPoly e c).evalEval s x=(graphPoly e d).evalEval s x)
 (d12 d13 d14 d23 d24 d34:ℂ):
 (∑k:I,c k*edgeValue (e k) d12 d13 d14 d23 d24 d34)=
 (∑k:I,d k*edgeValue (e k) d12 d13 d14 d23 d24 d34):=by
 apply global_contractions e c d p E h H hi
 have A:=exact_extremal_next e c d p E h H he ne T
 have D:graphPoly e (fun k=>c k-d k)=graphPoly e c-graphPoly e d:=by
  apply sub_eq_zero.mp
  apply bivariate_zero
  intro a b
  simp only [evalEval_sub,actual_graph_eval,sub_mul,Finset.sum_sub_distrib,sub_self]
 exact D.trans (sub_eq_zero.mpr A)
#print axioms two_allowed
#print axioms exact_prefactor
#print axioms sharp_two
#print axioms global_small
end AdS5CFT4.SUSY.ExtremalWard
