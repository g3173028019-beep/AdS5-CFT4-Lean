import AdS5CFT4.SUSY.FermionTraceOrderedRead
import Mathlib.Algebra.BigOperators.Fin
/-! Actual rank-three trace-cubic × trace-quintic exterior word.
The two paths are literal closed color cycles, including all
nonplanar/low-rank identities. Read them with eight true CAR modes. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
set_option backward.isDefEq.respectTransparency false

def cycle3{N:ℕ}(i j k:Fin N):List (Color N):=[(i,j),(j,k),(k,i)]
def cycle5{N:ℕ}(i j k l m:Fin N):List (Color N):=[(i,j),(j,k),(k,l),(l,m),(m,i)]

lemma trace3_paths(N:ℕ):traceWord N 3=∑i:Fin N,∑j:Fin N,∑k:Fin N,oddWordList (cycle3 i j k):=by
  have E:mat N^3=mat N*(mat N*mat N):=by rw [show (mat N)^3=mat N*(mat N)^2 from pow_succ' _ 2,pow_two]
  rw [traceWord,E]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum,cycle3,
    oddWordList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mat]

lemma trace5_paths(N:ℕ):traceWord N 5=∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,∑m:Fin N,
    oddWordList (cycle5 i j k l m):=by
  have E:mat N^5=mat N*(mat N*(mat N*(mat N*mat N))):=by
    rw [show (mat N)^5=mat N*(mat N)^4 from pow_succ' _ 4,
      show (mat N)^4=mat N*(mat N)^3 from pow_succ' _ 3,
      show (mat N)^3=mat N*(mat N)^2 from pow_succ' _ 2,pow_two]
  rw [traceWord,E]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum,cycle5,
    oddWordList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mat]

lemma oddWordList_append{N:ℕ}(l m:List (Color N)):
    oddWordList l*oddWordList m=oddWordList (l++m):=by simp [oddWordList,List.prod_append]

#print axioms trace3_paths
#print axioms trace5_paths
end AdS5CFT4.SUSY.FermionD2
