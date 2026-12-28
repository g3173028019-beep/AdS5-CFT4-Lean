import AdS5CFT4.SUSY.FullMixedOddRouteSign
import AdS5CFT4.SUSY.FullMixedWickColorLoops
/-! A literal computable forward and inverse permutation for
the actual recursive Wick route, suitable for small finite
exact enumerations without relying on classical inverse choice. -/
namespace AdS5CFT4.SUSY.FullMixed

def routeCompute{n:ℕ}(i:Fin (n+1))(p:TracePerm n):TracePerm (n+1) where
  toFun:=Fin.cases i (fun j=>i.succAbove (p j))
  invFun:=Fin.insertNth i 0 (fun j=>(p.symm j).succ)
  left_inv x:=by
    induction x using Fin.cases <;>simp
  right_inv x:=by
    induction x using Fin.succAboveCases i <;>simp

lemma routeCompute_eq{n:ℕ}(i:Fin (n+1))(p:TracePerm n):
    routeCompute i p=firstRoute i p:=by
  apply Equiv.ext;intro j
  induction j using Fin.cases <;>rfl

lemma routeCompute_sign{n:ℕ}(i:Fin (n+1))(p:TracePerm n):
    (routeCompute i p).sign=(-1:ℤˣ)^i.val*p.sign:=by
  rw [routeCompute_eq,firstRoute_actual_sign]

#print axioms routeCompute_eq
#print axioms routeCompute_sign
end AdS5CFT4.SUSY.FullMixed
