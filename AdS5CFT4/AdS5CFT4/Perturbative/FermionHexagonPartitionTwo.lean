import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Literal partition sum of the N=2 specialization of
Caetano--Fleury 1607.02542 Eqs.(3.12),(3.14),(3.17),(3.20).
The asymptotic hexagon factorization and empirical gluing sign are
physical inputs. The two-label ordered splitting, both complementary
sets and all six surviving configurations are genuinely summed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FermionPartition
open Finset
open scoped BigOperators

def pick(k:Fin 4):Finset (Fin 2):=
  if k=0 then ∅ else if k=1 then {0} else if k=2 then {1} else univ

theorem pick_surjective:Function.Surjective pick:=by
  intro A
  by_cases U:(0:Fin 2)∈A <;> by_cases V:(1:Fin 2)∈A
  · refine ⟨3,?_⟩;ext i;fin_cases i <;> simp [pick,U,V]
  · refine ⟨1,?_⟩;ext i;fin_cases i <;> simp [pick,U,V]
  · refine ⟨2,?_⟩;ext i;fin_cases i <;> simp [pick,U,V]
  · refine ⟨0,?_⟩;ext i;fin_cases i <;> simp [pick,U,V]

theorem pick_injective:Function.Injective pick:=by
  intro i j H
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals exfalso
  all_goals first
    | have E:=congrArg (fun A:Finset (Fin 2)=>(0:Fin 2)∈A) H
      simpa [pick] using E
    | have E:=congrArg (fun A:Finset (Fin 2)=>(1:Fin 2)∈A) H
      simpa [pick] using E

def splitFactor(a:Fin 2→ℂ)(S:Fin 2→Fin 2→ℂ)(α:Finset (Fin 2)):ℂ:=
  ∏ i∈αᶜ,a i*(∏ j∈α.filter (fun j => i < j),S i j)

def internal(h:Fin 2→Fin 2→ℂ)(α:Finset (Fin 2)):ℂ:=
  ∏ i∈α,∏ j∈α.filter (fun j => j < i),h i j

def crossProduct(h:Fin 2→Fin 2→ℂ)(α β:Finset (Fin 2)):ℂ:=
  ∏ i∈α,∏ j∈β,h i j

def hexBlock(h u v:Fin 2→Fin 2→ℂ)(α β:Finset (Fin 2)):ℂ:=
  if α.card=β.card then crossProduct h α β/(internal u α*internal v β) else 0

def signedTerm(a b:Fin 2→ℂ)(S T u v h k:Fin 2→Fin 2→ℂ)(α β:Finset (Fin 2)):ℂ:=
  (-1:ℂ)^(αᶜ.card*2)*splitFactor a S α*splitFactor b T β*
    hexBlock h u v α β*hexBlock (fun i j=> -k i j) (fun i j=> -v i j) (fun i j=> -u i j) βᶜ αᶜ

def partition(a b:Fin 2→ℂ)(S T u v h k:Fin 2→Fin 2→ℂ):ℂ:=
  ∑ i:Fin 4,∑ j:Fin 4,signedTerm a b S T u v h k (pick i) (pick j)

theorem compl0:({0}:Finset (Fin 2))ᶜ={1}:=by decide
theorem compl1:({1}:Finset (Fin 2))ᶜ={0}:=by decide

theorem filter_univ_zero:((univ:Finset (Fin 2)).filter (fun j=>j<0))=∅:=by decide
theorem filter_univ_one:((univ:Finset (Fin 2)).filter (fun j=>j<1))={0}:=by decide

def full(h:Fin 2→Fin 2→ℂ):ℂ:=h 0 0*h 0 1*h 1 0*h 1 1

theorem internal_empty(h:Fin 2→Fin 2→ℂ):internal h ∅=1:=by simp [internal]
theorem internal_single(h:Fin 2→Fin 2→ℂ)(i:Fin 2):internal h {i}=1:=by
  unfold internal
  rw [prod_singleton]
  have E:({i}:Finset (Fin 2)).filter (fun j => j < i)=∅:=by
    ext j
    simp only [mem_filter,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl,H⟩
    exact (lt_irrefl _ H)
  rw [E,prod_empty]
theorem internal_all(h:Fin 2→Fin 2→ℂ):internal h univ=h 1 0:=by
  unfold internal
  rw [Fin.prod_univ_two,filter_univ_zero,filter_univ_one]
  simp

theorem cross_all(h:Fin 2→Fin 2→ℂ):crossProduct h univ univ=full h:=by
  unfold crossProduct full
  simp [Fin.prod_univ_two]
  ring

theorem block_empty(h u v:Fin 2→Fin 2→ℂ):hexBlock h u v ∅ ∅=1:=by simp [hexBlock,crossProduct,internal]
theorem block_single(h u v:Fin 2→Fin 2→ℂ)(i j:Fin 2):hexBlock h u v {i} {j}=h i j:=by
  simp [hexBlock,crossProduct,internal_single]
theorem block_full(h u v:Fin 2→Fin 2→ℂ):hexBlock h u v univ univ=full h/(u 1 0*v 1 0):=by
  simp [hexBlock,cross_all,internal_all]

theorem split_empty(a:Fin 2→ℂ)(S:Fin 2→Fin 2→ℂ):splitFactor a S ∅=a 0*a 1:=by
  simp [splitFactor,Fin.prod_univ_two]
theorem split_left(a:Fin 2→ℂ)(S:Fin 2→Fin 2→ℂ):splitFactor a S {0}=a 1:=by
  have E:({0}:Finset (Fin 2)).filter (fun j=>1<j)=∅:=by decide
  simp [splitFactor,compl0,E]
theorem split_right(a:Fin 2→ℂ)(S:Fin 2→Fin 2→ℂ):splitFactor a S {1}=a 0*S 0 1:=by
  have E:({1}:Finset (Fin 2)).filter (fun j=>0<j)={1}:=by decide
  simp [splitFactor,compl1,E]
theorem split_all(a:Fin 2→ℂ)(S:Fin 2→Fin 2→ℂ):splitFactor a S univ=1:=by simp [splitFactor]

/-- Six surviving terms in the exact paired zero-total-momentum source. -/
def sixTerms(a b:Fin 2→ℂ)(S T u v h k:Fin 2→Fin 2→ℂ):ℂ:=
    full h/(u 1 0*v 1 0)+full k/(u 1 0*v 1 0)
    -a 1*b 1*h 0 0*k 1 1
    -a 1*(b 0*T 0 1)*h 0 1*k 0 1
    -(a 0*S 0 1)*b 1*h 1 0*k 1 0
    -(a 0*S 0 1)*(b 0*T 0 1)*h 1 1*k 0 0

theorem actual_six_partitions(a b:Fin 2→ℂ)(S T u v h k:Fin 2→Fin 2→ℂ)
    (A:a 0*a 1=1)(B:b 0*b 1=1):
    partition a b S T u v h k=sixTerms a b S T u v h k:=by
  unfold partition
  simp only [Fin.sum_univ_four]
  simp [pick,signedTerm,block_empty,block_single,block_full,split_empty,split_left,split_right,split_all,
    compl0,compl1,A,B,hexBlock,cross_all,internal_empty,internal_single,internal_all,full,
    sixTerms,crossProduct,Fin.prod_univ_two]
  ring

#print axioms pick_surjective
#print axioms pick_injective
#print axioms actual_six_partitions
end AdS5CFT4.Perturbative.FermionPartition
