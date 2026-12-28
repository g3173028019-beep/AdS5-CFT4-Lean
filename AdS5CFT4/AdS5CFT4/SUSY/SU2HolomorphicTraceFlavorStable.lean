import AdS5CFT4.SUSY.SU2HolomorphicHighestTraceInclusion
import AdS5CFT4.SUSY.SU2HolomorphicFlavorCentral

/-! Each actual homogeneous physical trace space is
stable under the actual gl(3) derivative action. Use the
genuine trace reduction, true Gram/determinant generators,
and polynomial product rule; no arbitrary operator-space
ansatz is imposed. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Matrix Finset Set
open scoped BigOperators Matrix

def goodFlavor(a b:Fin 3)(n:ℕ)(p:Three):Prop:=
  p∈actualTraceSpace n∧flavorE a b p∈actualTraceSpace n

lemma good_one(a b:Fin 3):goodFlavor a b 0 1:=by
  exact ⟨actual_trace_one,by simp [flavorE]⟩

lemma good_mul{a b:Fin 3}{n m:ℕ}{p q:Three}(P:goodFlavor a b n p)(Q:goodFlavor a b m q):
    goodFlavor a b (n+m) (p*q):=by
  refine ⟨actual_trace_mul P.1 Q.1,?_⟩
  rw [flavorE_mul]
  exact (actualTraceSpace _).add_mem (actual_trace_mul P.2 Q.1) (actual_trace_mul P.1 Q.2)

lemma good_pow {a b:Fin 3}{n:ℕ}{p:Three}(P:goodFlavor a b n p)(k:ℕ):
    goodFlavor a b (n*k) (p^k):=by
  induction k with
  |zero=>simpa using good_one a b
  |succ k ih=>
    rw [pow_succ,Nat.mul_succ]
    exact good_mul ih P

lemma good_prod {a b:Fin 3}{ι:Type*}(s:Finset ι)(d:ι→ℕ)(f:ι→Three)
    (P:∀i∈s,goodFlavor a b (d i) (f i)):
    goodFlavor a b (∑i∈s,d i) (∏i∈s,f i):=by
  classical
  induction s using Finset.induction_on with
  |empty=>simpa using good_one a b
  |insert i s I ih=>
    rw [sum_insert I,prod_insert I]
    exact good_mul (P _ (mem_insert_self _ _))
      (ih fun j J=>P j (mem_insert_of_mem J))

lemma gram_good(a b i j:Fin 3):goodFlavor a b 2 (gramEntry i j):=by
  refine ⟨gramEntry_trace i j,?_⟩
  rw [gram_flavor]
  apply (actualTraceSpace 2).add_mem
  · split
    · exact gramEntry_trace _ _
    · exact (actualTraceSpace _).zero_mem
  · split
    · exact gramEntry_trace _ _
    · exact (actualTraceSpace _).zero_mem

lemma gramSix_good(a b:Fin 3)(i:Fin 6):goodFlavor a b 2 (gramSix i):=by
  fin_cases i <;>simp [gramSix,gram_good]

lemma orient_good(a b:Fin 3)(v:Bool):goodFlavor a b (if v then 3 else 0) (orientFactor v):=by
  cases v
  · exact good_one a b
  · refine ⟨determinant_trace,?_⟩
    change flavorE a b determinantState∈actualTraceSpace 3
    rw [actual_det_flavor]
    split
    · exact determinant_trace
    · exact (actualTraceSpace _).zero_mem

theorem basis_good(a b:Fin 3)(n:ℕ)(p:GramBasisIndex n):
    goodFlavor a b n (gramBasisValue n p):=by
  unfold gramBasisValue
  have P:=good_prod (a:=a) (b:=b) (s:=univ)
    (fun i:Fin 6=>2*(p.val.1 i).val) (fun i=>gramSix i^(p.val.1 i).val)
    (fun i _=>good_pow (gramSix_good a b i) _)
  have J:=good_mul P (orient_good a b p.val.2)
  rw [←Finset.mul_sum] at J
  have E:=p.property
  unfold basisWeight at E
  rw [E] at J
  exact J

theorem actual_trace_eq_count(n:ℕ):actualTraceSpace n=countSpan n:=by
  apply le_antisymm (actual_trace_count_inclusion n)
  unfold countSpan
  apply Submodule.span_le.mpr
  rintro p ⟨i,rfl⟩
  exact (basis_good 0 0 n i).1

theorem actual_trace_flavor_stable(a b:Fin 3)(n:ℕ)(p:Three)(P:p∈actualTraceSpace n):
    flavorE a b p∈actualTraceSpace n:=by
  rw [actual_trace_eq_count n] at P
  change p∈Submodule.span ℂ (Set.range (gramBasisValue n)) at P
  induction P using Submodule.span_induction with
  |mem x X=>
    rcases X with ⟨i,rfl⟩
    exact (basis_good a b n i).2
  |zero=>simp [flavorE]
  |add x y _ _ X Y=>rw [flavorE_add];exact (actualTraceSpace _).add_mem X Y
  |smul c x _ X=>
    change Eop a b (c • x)∈_
    rw [map_smul,Eop_apply]
    exact (actualTraceSpace _).smul_mem c X

#print axioms actual_trace_eq_count
#print axioms actual_trace_flavor_stable
end AdS5CFT4.SUSY.SU2Holomorphic
