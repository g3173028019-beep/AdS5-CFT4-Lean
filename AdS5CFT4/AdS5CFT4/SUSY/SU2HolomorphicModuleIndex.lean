import AdS5CFT4.SUSY.SU2HolomorphicHilbertGrouping
import AdS5CFT4.SUSY.SU2HolomorphicFlavorModule
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite genuine family at fixed total degree, with
explicit distinct highest weights and exact cyclic-module
containment in the true trace space. This finite packet is
the input to the standard compact highest-weight theorem,
not a formal list of putative states. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Finset Set
open scoped BigOperators

abbrev ModuleIndex(n:ℕ):=DegreeFiber wordWeight n

def moduleBound(n:ℕ)(p:ModuleIndex n):(Fin (n+1)×Fin (n+1))×Fin (n+1):=
  ((⟨p.val.1.1,by have H:=p.property;unfold wordWeight at H;omega⟩,
    ⟨p.val.1.2,by have H:=p.property;unfold wordWeight at H;omega⟩),
    ⟨p.val.2,by have H:=p.property;unfold wordWeight at H;omega⟩)

lemma moduleBound_injective(n:ℕ):Function.Injective (moduleBound n):=by
  intro p q E
  apply Subtype.ext
  have A:=congrArg (fun v:((Fin (n+1)×Fin (n+1))×Fin (n+1))=>v.1.1.val) E
  have B:=congrArg (fun v:((Fin (n+1)×Fin (n+1))×Fin (n+1))=>v.1.2.val) E
  have C:=congrArg (fun v:((Fin (n+1)×Fin (n+1))×Fin (n+1))=>v.2.val) E
  exact Prod.ext (Prod.ext A B) C

instance(n:ℕ):Fintype (ModuleIndex n):=by
  letI:Finite (ModuleIndex n):=Finite.of_injective _ (moduleBound_injective n)
  exact Fintype.ofFinite _

def weightDimension(p:Powers):ℕ:=(2*p.1.1+1)*(2*p.1.2+1)*(p.1.1+p.1.2+1)

lemma module_cast_dimension(p:Powers):moduleDim p=(weightDimension p:ℝ):=by
  unfold moduleDim weightDimension dimWt
  push_cast
  ring

lemma actual_module_degree_dim(n:ℕ):
    moduleDegreeDim n=(∑p:ModuleIndex n,weightDimension p.val:ℕ):=by
  unfold moduleDegreeDim groupCount
  rw [tsum_fintype,Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  exact module_cast_dimension p.val

def moduleWeight(p:Powers):Fin 3→ℂ:=trueWeight p.1.1 p.1.2 p.2

theorem distinct_weights:Function.Injective moduleWeight:=by
  intro p q E
  have H2:=congrFun E 2
  have H1:=congrFun E 1
  have H0:=congrFun E 0
  simp [moduleWeight,trueWeight] at H2 H1 H0
  have C:p.2=q.2:=by exact_mod_cast H2
  have B:p.1.2=q.1.2:=by
    rw [C] at H1
    exact_mod_cast (show (p.1.2:ℂ)=(q.1.2:ℂ) by linear_combination H1/2)
  have A:p.1.1=q.1.1:=by
    rw [B,C] at H0
    exact_mod_cast (show (p.1.1:ℂ)=(q.1.1:ℂ) by linear_combination H0/2)
  exact Prod.ext (Prod.ext A B) C

def familyModule(n:ℕ)(p:ModuleIndex n):Submodule ℂ Three:=
  towerModule p.val.1.1 p.val.1.2 p.val.2

lemma actual_family_in_trace(n:ℕ)(p:ModuleIndex n):familyModule n p≤actualTraceSpace n:=by
  unfold familyModule
  have H:=tower_module_trace p.val.1.1 p.val.1.2 p.val.2
  change _≤actualTraceSpace (wordWeight p.val) at H
  rwa [p.property] at H

instance actual_trace_finite(n:ℕ):FiniteDimensional ℂ (actualTraceSpace n):=by
  rw [actual_trace_eq_count n]
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)

instance module_finite(n:ℕ)(p:ModuleIndex n):FiniteDimensional ℂ (familyModule n p):=
  Submodule.finiteDimensional_of_le (actual_family_in_trace n p)

def familyInclusion(n:ℕ)(p:ModuleIndex n):familyModule n p→ₗ[ℂ]actualTraceSpace n:=
  Submodule.inclusion (actual_family_in_trace n p)

def familyJoin(n:ℕ):((p:ModuleIndex n)→familyModule n p)→ₗ[ℂ]actualTraceSpace n where
  toFun v:=∑p,familyInclusion n p (v p)
  map_add':=by simp [Finset.sum_add_distrib]
  map_smul':=by simp [Finset.smul_sum]

#print axioms actual_module_degree_dim
#print axioms distinct_weights
#print axioms actual_family_in_trace
end AdS5CFT4.SUSY.SU2Holomorphic
