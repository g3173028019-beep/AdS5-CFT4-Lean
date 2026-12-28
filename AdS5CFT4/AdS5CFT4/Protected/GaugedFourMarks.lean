import AdS5CFT4.Protected.GaugedScalarPotential
import Mathlib.Algebra.Polynomial.Eval.Defs
/-! # Extracting four distinct sources from literal noncommuting trace polynomials
A base-five substitution into an ordinary complex polynomial detects the
squarefree monomial in four independent sources: none of the four slot
occupancies can exceed four. The coefficient is computed from the full
matrix product, not from a guessed assignment of permutation multiplicities. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar.Marks
set_option backward.isDefEq.respectTransparency false
open BigOperators Matrix Polynomial
open StressWick
abbrev Label:=Fin 4
abbrev W:=Label×Label×Label×Label
def wt (i:Label):ℕ:=5^(i:ℕ)
def weight (w:W):ℕ:=wt w.1+wt w.2.1+wt w.2.2.1+wt w.2.2.2
def selected:Finset W:=Finset.univ.filter (fun w=>weight w=156)
def formal (f:W→ℂ):ℂ[X]:=∑ w:W,monomial (weight w) (f w)
theorem selected_coeff (f:W→ℂ):(formal f).coeff 156=∑ w ∈selected,f w:=by
  classical
  rw [formal,finsetSum_coeff,selected,Finset.sum_filter];apply Finset.sum_congr rfl;intro w _
  by_cases h:weight w=156
  · simp [coeff_monomial,h]
  · simp [coeff_monomial,h,Ne.symm h]
def path (A:Label→M) (z:ℂ):M:=∑ i:Label,z^(wt i) • A i
def trw (A B C D:Label→M) (w:W):ℂ:=(A w.1*B w.2.1*C w.2.2.1*D w.2.2.2).trace
def twow (A B C D:Label→M) (w:W):ℂ:=(A w.1*B w.2.1).trace*(C w.2.2.1*D w.2.2.2).trace
lemma eval_formal (f:W→ℂ) (z:ℂ):
    (formal f).eval z=∑ i:Label,∑ j:Label,∑ k:Label,∑ l:Label,
      z^(wt i)*z^(wt j)*z^(wt k)*z^(wt l)*f (i,j,k,l):=by
  classical
  unfold formal
  simp only [eval_finsetSum,eval_monomial,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _
  unfold weight;dsimp only;rw [pow_add,pow_add,pow_add];ring
private lemma reverse_four (f:Label→Label→Label→Label→ℂ):
    (∑ i,∑ j,∑ k,∑ l,f i j k l)=∑ l,∑ k,∑ j,∑ i,f i j k l:=by
  conv_lhs =>
    enter [2,i,2,j];rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,i];rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro l _
  conv_lhs =>
    enter [2,i];rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _;rw [Finset.sum_comm]
theorem original_trace (A B C D:Label→M) (z:ℂ):
    (formal (trw A B C D)).eval z=(path A z*path B z*path C z*path D z).trace:=by
  unfold path;rw [eval_formal,reverse_four]
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _
  unfold trw;dsimp only;ring
theorem original_double (A B C D:Label→M) (z:ℂ):
    (formal (twow A B C D)).eval z=(path A z*path B z).trace*(path C z*path D z).trace:=by
  unfold path;rw [eval_formal,reverse_four]
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_eq_mul]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro l _
  unfold twow;dsimp only;ring
def proj (a:Y):M:=outer a a
lemma pol_sym (a b:Y):pol a b=pol b a:=by unfold pol;simp_rw [mul_comm]
lemma outer_mult (a b c e:Y):outer a b*outer c e=pol b c • outer a e:=by
  ext i j;rw [Matrix.mul_apply];unfold outer pol;change _=(∑ l,b l*c l)*(a i*e j)
  rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro l _;ring
lemma outer_trace (a b:Y):(outer a b).trace=pol a b:=rfl
lemma four_rank_one (a b c e:Y):(proj a*proj b*proj c*proj e).trace=pol a b*pol b c*pol c e*pol e a:=by
  unfold proj;rw [outer_mult,smul_mul_assoc,outer_mult,smul_mul_assoc,smul_mul_assoc,outer_mult,trace_smul,trace_smul,trace_smul,outer_trace,pol_sym a e];simp only [smul_eq_mul];ring
lemma two_rank_one (a b:Y):(proj a*proj b).trace=pol a b^2:=by unfold proj;rw [outer_mult,trace_smul,outer_trace,smul_eq_mul];ring
def ordered : List W := [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),(1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),(2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),(3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]
theorem enumeration : selected=ordered.toFinset:=by decide
theorem no_duplicate : ordered.Nodup:=by decide
end AdS5CFT4.Protected.GaugedScalar.Marks
#print axioms AdS5CFT4.Protected.GaugedScalar.Marks.original_trace
#print axioms AdS5CFT4.Protected.GaugedScalar.Marks.enumeration
