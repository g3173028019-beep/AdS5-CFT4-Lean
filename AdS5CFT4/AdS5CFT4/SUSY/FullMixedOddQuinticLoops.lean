import AdS5CFT4.SUSY.FullMixedOrbitMinimum
import AdS5CFT4.SUSY.FullMixedSignedRouteSum
/-! Exact signed color-loop coefficients for the physical
single-length-five odd trace, computed from the 5! genuine routes.
The quotient orbit count is independently equivalent to the
computable minimum representative count. -/
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators

def quinticCycle:TracePerm 5:=finRotate 5
def quinticCoeff(c:Fin 6):ℤ:=
  signedRoutes 5 (fun p=>if orbitMinCount (wickLoop quinticCycle quinticCycle p)=c.val then 1 else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem actual_quintic_coeff(c:Fin 6):quinticCoeff c=
    if c=1 then 20 else if c=3 then -25 else if c=5 then 5 else 0:=by
  fin_cases c <;>decide

theorem quinticCoeff_read(c:Fin 6):
    quinticCoeff c=∑p:TracePerm 5,(p.sign:ℤ)*
      (if loopCount (wickLoop quinticCycle quinticCycle p)=c.val then 1 else 0):=by
  classical
  unfold quinticCoeff
  rw [signedRoutes_eq]
  simp only [actual_loop_minimum_count,Int.cast_id]

#print axioms actual_quintic_coeff
#print axioms quinticCoeff_read
end AdS5CFT4.SUSY.FullMixed
