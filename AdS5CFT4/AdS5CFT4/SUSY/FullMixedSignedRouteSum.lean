import AdS5CFT4.SUSY.FullMixedFiniteRouteCompute
/-! Computable signed sum over all true Wick permutations. The
recursive route space is bijective with the permutation set,
and its parity is the actual fermionic ordering sign. -/
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators

def foldFin {R:Type*}[AddMonoid R]:(n:ℕ)→(Fin n→R)→R
  | 0,_=>0
  | n+1,f=>f 0+foldFin n (f∘Fin.succ)

lemma foldFin_eq {R:Type*}[AddCommMonoid R](n:ℕ)(f:Fin n→R):foldFin n f=∑ i:Fin n,f i:=by
  induction n with
  | zero=>simp [foldFin]
  | succ n ih=>rw [foldFin,ih,Fin.sum_univ_succ];rfl

def signedRoutes {R:Type*}[Ring R]:(n:ℕ)→(TracePerm n→R)→R
  | 0,f=>f 1
  | n+1,f=>foldFin (n+1) (fun i=>((-1:R)^i.val)*signedRoutes n (fun p=>f (routeCompute i p)))

theorem signedRoutes_eq {R:Type*}[Ring R](n:ℕ)(f:TracePerm n→R):
    signedRoutes n f=∑p:TracePerm n,(((p.sign:ℤ):R)*f p):=by
  classical
  induction n with
  | zero=>
    have E(p:TracePerm 0):p=1:=Subsingleton.elim _ _
    rw [signedRoutes,Finset.sum_eq_single 1]
    · simp
    · intro p _ h;exact (h (E p)).elim
    · simp
  | succ n ih=>
    rw [signedRoutes,foldFin_eq,←Equiv.sum_comp (routeEquiv n),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    change (-1:R)^i.val*(((p.sign:ℤ):R)*f (routeCompute i p))=
      (((firstRoute i p).sign:ℤ):R)*f (firstRoute i p)
    rw [routeCompute_eq,firstRoute_actual_sign]
    simp [mul_assoc]

#print axioms foldFin_eq
#print axioms signedRoutes_eq
end AdS5CFT4.SUSY.FullMixed
