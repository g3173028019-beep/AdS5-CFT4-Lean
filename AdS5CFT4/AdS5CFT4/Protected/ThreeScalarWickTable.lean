import AdS5CFT4.Protected.ThreeScalarWickEliminate
/-! Finite Wick table: each entry is a number of the eight actual
swap configurations. Its five columns distinguish no equality,
01, 02, 12, and at least two independent equalities. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Finset
open scoped Classical

def kernel{d:ℕ}(p q:Fin 5)(u:Fin 3→Fin d):ℂ:=
 ∑b:Fin 3→Bool,if residual p q b u then 1 else 0

lemma expand_switches{d:ℕ}(p q:Fin 5)(u:Fin 3→Fin d):
 kernel p q u=∑c:Bool×Bool×Bool,if residual p q ![c.1,c.2.1,c.2.2] u then 1 else 0:=by
 unfold kernel
 rw [←Equiv.sum_comp switches.symm]
 rfl

def table:Fin 5→Fin 5→Fin 5→ℂ:=![
 ![![8,0,0,0,0],![0,0,0,0,8],![0,0,0,8,0],![0,0,8,0,0],![0,8,0,0,0]],
 ![![0,0,0,0,8],![1,1,1,1,4],![0,0,4,0,4],![0,4,0,0,4],![0,0,0,4,4]],
 ![![0,0,0,8,0],![0,2,2,0,4],![4,0,0,4,0],![0,0,0,0,8],![0,0,0,0,8]],
 ![![0,0,0,8,0],![0,2,2,0,4],![0,0,0,0,8],![4,0,0,4,0],![0,0,0,0,8]],
 ![![0,0,0,8,0],![0,2,2,0,4],![0,0,0,0,8],![0,0,0,0,8],![4,0,0,4,0]]]

def equalIndicators{d:ℕ}(u:Fin 3→Fin d):Fin 5→ℂ:=![
 1,if u 0=u 1 then 1 else 0,if u 0=u 2 then 1 else 0,
 if u 1=u 2 then 1 else 0,if u 0=u 1∧u 0=u 2 then 1 else 0]

set_option maxHeartbeats 2500000 in
theorem actual_table{d:ℕ}(p q:Fin 5)(u:Fin 3→Fin d):
 kernel p q u=∑k:Fin 5,table p q k*equalIndicators u k:=by
 rw [expand_switches,Fintype.sum_prod_type]
 simp_rw [Fintype.sum_prod_type,Fintype.sum_bool]
 fin_cases p <;>fin_cases q <;>
 simp [residual_three,determined,switch_read,rep,other,layout,flavor,table,equalIndicators,
   Fin.sum_univ_succ,Fin.sum_univ_two,eq_comm, and_assoc, and_left_comm,and_comm] <;>
 by_cases h01:u 0=u 1 <;>by_cases h02:u 0=u 2 <;>by_cases h12:u 1=u 2
 all_goals (try simp_all [eq_comm])
 all_goals ring

#print axioms actual_table
end AdS5CFT4.Protected.ThreeScalarGram
