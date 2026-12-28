import AdS5CFT4.SUSY.SU2HolomorphicMultiTraceReduce
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A genuine dimension upper bound for the complete
degree-n Pauli-chart trace operator space. A normal-form
term contributes one of the six-exponent vectors with
one binary orientation factor. Distinct words or even
distinct Gram labels need not be independent, so this is
an upper bound until the explicit highest modules saturate
it. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Matrix Finset Set
open scoped BigOperators Matrix

def basisWeight (e:Fin 6→ℕ)(b:Bool):ℕ:=2*(∑i,e i)+(if b then 3 else 0)

def GramBasisIndex(n:ℕ):Type:=
  {p:(Fin 6→Fin (n+1))×Bool // basisWeight (fun i=>(p.1 i).val) p.2=n}

instance(n:ℕ):Fintype (GramBasisIndex n):=by unfold GramBasisIndex;infer_instance

def gramBasisValue(n:ℕ)(i:GramBasisIndex n):Three:=
  (∏k:Fin 6,gramSix k^(i.val.1 k).val)*orientFactor i.val.2

lemma gramProd_count(l:List (Fin 6)):gramProd l=∏i:Fin 6,gramSix i^l.count i:=by
  unfold gramProd
  rw [prod_list_map_count]
  apply Finset.prod_subset (subset_univ _)
  intro i _ I
  rw [List.count_eq_zero_of_not_mem (by simpa using I),pow_zero]

lemma count_total(l:List (Fin 6)):∑i:Fin 6,l.count i=l.length:=by
  have E:∑i∈l.toFinset,l.count i=l.length:=List.sum_toFinset_count_eq_length l
  rw [←E]
  symm
  apply Finset.sum_subset (subset_univ _)
  intro i _ I
  exact List.count_eq_zero_of_not_mem (by simpa using I)

def monIndex(n:ℕ)(t:InvMonomial)(H:weightInvMon t=n):GramBasisIndex n:=
  ⟨(fun i=>⟨t.grams.count i,by have J:=List.count_le_length (a:=i) (l:=t.grams);unfold weightInvMon at H;omega⟩,
    t.orientation),by simp [basisWeight,count_total,←H,weightInvMon]⟩

theorem actual_monomial_basis(n:ℕ)(t:InvMonomial)(H:weightInvMon t=n):
    evalInvMon t=t.coefficient • gramBasisValue n (monIndex n t H):=by
  unfold evalInvMon gramBasisValue monIndex
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,gramProd_count]
  ring

def countSpan(n:ℕ):Submodule ℂ Three:=Submodule.span ℂ (Set.range (gramBasisValue n))
def actualTraceSpace(n:ℕ):Submodule ℂ Three:=
  Submodule.span ℂ {p|∃w:List (List (Fin 3)),multiLength w=n∧p=actualMultiTrace w}

theorem actual_trace_in_count(n:ℕ)(w:List (List (Fin 3)))(H:multiLength w=n):
    actualMultiTrace w∈countSpan n:=by
  rw [actual_multi_normal]
  have T:∀t∈multiNormal w,evalInvMon t∈countSpan n:=by
    intro t M
    have W:weightInvMon t=n:=(multi_normal_grade w t M).trans H
    rw [actual_monomial_basis n t W]
    exact (countSpan n).smul_mem _
      (Submodule.subset_span ⟨_,rfl⟩)
  unfold evalInvList
  apply (countSpan n).list_sum_mem
  intro p P
  obtain ⟨t,Ht,rfl⟩:=List.mem_map.mp P
  exact T t Ht

theorem actual_trace_count_inclusion(n:ℕ):actualTraceSpace n≤countSpan n:=by
  unfold actualTraceSpace
  apply Submodule.span_le.mpr
  rintro p ⟨w,H,rfl⟩
  exact actual_trace_in_count n w H

theorem actual_trace_dimension_upper(n:ℕ):
    Module.finrank ℂ (actualTraceSpace n)≤Fintype.card (GramBasisIndex n):=by
  classical
  letI:FiniteDimensional ℂ (countSpan n):=FiniteDimensional.span_of_finite _ (Set.finite_range _)
  exact (Submodule.finrank_mono (actual_trace_count_inclusion n)).trans
    (finrank_range_le_card _)

#print axioms actual_trace_count_inclusion
#print axioms actual_trace_dimension_upper
end AdS5CFT4.SUSY.SU2Holomorphic
