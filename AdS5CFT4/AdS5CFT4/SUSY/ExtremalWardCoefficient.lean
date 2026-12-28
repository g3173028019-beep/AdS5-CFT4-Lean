import AdS5CFT4.SUSY.ExtremalWardGraphSupport
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! Independent formal cross-ratio coefficients. The actual two
R-root map to (sigma,tau) is surjective over C, so vanishing of a
normalized Ward polynomial forces each aggregated contraction
coefficient to vanish, not just its value on a generic patch. -/
noncomputable section
open Polynomial BigOperators
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.ExtremalWard
open MixedWard
variable {I:Type*}[Fintype I]
def rawPoly(e:I→Edges)(c:I→ℂ):ℂ[X][Y]:=
 ∑k:I,C (C (c k)*X^(e k).e13)*X^(e k).e23
lemma raw_eval(e:I→Edges)(c:I→ℂ)(u v:ℂ):
 (rawPoly e c).evalEval u v=∑k:I,c k*u^(e k).e13*v^(e k).e23:=by
 simp [rawPoly,evalEval_finsetSum,evalEval_mul,evalEval_C,evalEval_pow]
theorem root_surjective(u v:ℂ):∃a b:ℂ,a*b=u∧(1-a)*(1-b)=v:=by
 let s:=1+u-v
 obtain ⟨d,D⟩:=IsAlgClosed.exists_pow_nat_eq (s^2-4*u) (n:=2) (by decide)
 refine ⟨(s+d)/2,(s-d)/2,?_,?_⟩
 · linear_combination -D/4
 · dsimp [s] at *
   linear_combination -D/4
lemma bivariate_zero(P:ℂ[X][Y])(H:∀u v:ℂ,P.evalEval u v=0):P=0:=by
 apply Polynomial.ext
 intro j
 apply zero_of_eval_all
 intro u
 have A:P.map (evalRingHom u)=0:=by
  apply zero_of_eval_all
  intro v
  rw [map_evalRingHom_eval]
  exact H u v
 have B:=congrArg (fun q:ℂ[X]=>q.coeff j) A
 simpa [coeff_map] using B
theorem raw_zero_iff(e:I→Edges)(c:I→ℂ):rawPoly e c=0 ↔ graphPoly e c=0:=by
 constructor
 · intro H
   apply bivariate_zero
   intro a b
   rw [actual_graph_eval,←raw_eval]
   simp [H]
 · intro H
   apply bivariate_zero
   intro u v
   obtain ⟨a,b,S,T⟩:=root_surjective u v
   rw [←S,←T,raw_eval,←actual_graph_eval]
   simp [H]
theorem raw_coefficient(e:I→Edges)(c:I→ℂ)(i j:ℕ):
 ((rawPoly e c).coeff j).coeff i=
 ∑k:I,if i=(e k).e13∧j=(e k).e23 then c k else 0:=by
 simp only [rawPoly,finsetSum_coeff,coeff_C_mul_X_pow]
 apply Finset.sum_congr rfl
 intro k _
 by_cases hj:j=(e k).e23 <;> simp [hj,coeff_C_mul_X_pow]
/-- With coefficients indexed by distinct literal graphs, the
Ward vanishing identity determines each individual coefficient.
The reconstruction holds even at degenerate polarization
pairings, where one cannot divide by the original prefactor. -/
theorem individual_coeff(e:I→Edges)(c:I→ℂ)(p:Weights)(E:ℕ)(h:deficit p E)
 (H:∀k,Balanced4 (e k) p)(hi:Function.Injective e)(Z:graphPoly e c=0)(k:I):c k=0:=by
 classical
 have A:=raw_coefficient e c (e k).e13 (e k).e23
 rw [(raw_zero_iff e c).mpr Z,coeff_zero,coeff_zero] at A
 rw [Finset.sum_eq_single k] at A
 · simpa using A.symm
 · intro l hl n
   have C:¬ ((e k).e13=(e l).e13∧(e k).e23=(e l).e23):=by
    intro G
    apply n
    apply hi
    rw [(actual_support (H l) h).2,(actual_support (H k) h).2, G.1,G.2]
   simp [C]
 · simp
theorem global_contractions(e:I→Edges)(c d:I→ℂ)(p:Weights)(E:ℕ)(h:deficit p E)
 (H:∀k,Balanced4 (e k) p)(hi:Function.Injective e)
 (Z:graphPoly e (fun k=>c k-d k)=0)(d12 d13 d14 d23 d24 d34:ℂ):
 (∑k:I,c k*edgeValue (e k) d12 d13 d14 d23 d24 d34)=
 ∑k:I,d k*edgeValue (e k) d12 d13 d14 d23 d24 d34:=by
 apply Finset.sum_congr rfl
 intro k _
 have D:=individual_coeff e (fun k=>c k-d k) p E h H hi Z k
 rw [sub_eq_zero.mp D]
#print axioms root_surjective
#print axioms raw_zero_iff
#print axioms raw_coefficient
#print axioms individual_coeff
#print axioms global_contractions
end AdS5CFT4.SUSY.ExtremalWard
