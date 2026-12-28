import AdS5CFT4.SUSY.FullMixedExtremalCreator
import Mathlib.Logic.Equiv.Fin.Basic

/-! Actual physical multiplication is the disjoint union
of the two color graphs in the original slot order.
No new independent trace labels or signless symmetrization. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

def blockPerm {m n:ℕ}(s:TracePerm m)(t:TracePerm n):TracePerm (m+n):=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr s t).trans finSumFinEquiv)

def blockColorEquiv (N m n:ℕ):Colors N (m+n)≃Colors N m×Colors N n where
  toFun c:=(c∘Fin.castAdd n,c∘Fin.natAdd m)
  invFun p:=Fin.append p.1 p.2
  left_inv c:=by
    funext i
    refine Fin.addCases ?_ ?_ i <;>intro j <;>simp
  right_inv p:=by
    rcases p with ⟨u,v⟩
    apply Prod.ext <;>funext i <;>simp

lemma actual_block_left {m n:ℕ}(s:TracePerm m)(t:TracePerm n)(i:Fin m):
    blockPerm s t (Fin.castAdd n i)=Fin.castAdd n (s i):=by simp [blockPerm]
lemma actual_block_right {m n:ℕ}(s:TracePerm m)(t:TracePerm n)(i:Fin n):
    blockPerm s t (Fin.natAdd m i)=Fin.natAdd m (t i):=by simp [blockPerm]

lemma actual_block_word {K L N m n:ℕ}
    (a:Fin m→Label K L)(s:TracePerm m)(b:Fin n→Label K L)(t:TracePerm n)
    (u:Colors N m)(v:Colors N n):
    colorWord (Fin.append a b) (blockPerm s t) (Fin.append u v)=
      Fin.append (colorWord a s u) (colorWord b t v):=by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j;simp [colorWord,actual_block_left]
  · intro j;simp [colorWord,actual_block_right]

theorem actual_trace_product_block {K L N m n:ℕ}
    (a:Fin m→Label K L)(s:TracePerm m)(b:Fin n→Label K L)(t:TracePerm n):
    suTraceCreation (N:=N) a s (suTraceState b t)=
      suTraceState (Fin.append a b) (blockPerm s t):=by
  rw [actual_trace_creation,actual_trace_creation,suTraceCreation,LinearMap.sum_apply]
  simp_rw [map_sum,actual_tuple_product,←actual_block_word]
  rw [←Fintype.sum_prod_type (f:=fun p:Colors N m×Colors N n=>
    suTuple (colorWord (Fin.append a b) (blockPerm s t) (Fin.append p.1 p.2)))]
  exact (Equiv.sum_comp (blockColorEquiv N m n).symm
    (fun u=>suTuple (colorWord (Fin.append a b) (blockPerm s t) u)))

#print axioms actual_block_word
#print axioms actual_trace_product_block
end AdS5CFT4.SUSY.FullMixed
