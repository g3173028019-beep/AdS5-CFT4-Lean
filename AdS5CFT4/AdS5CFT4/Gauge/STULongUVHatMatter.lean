import AdS5CFT4.Gauge.STULongUVHatSource
/-! Physical weighted UV system. The BF-bound pairs are
divided by t² including their original r∂r velocities; their
source logs survive. Original electric axions are *not*
divided by t², since their derivative rather than their value
is the Maxwell curl source. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
def uvHatBForce(J:HorCoeff)(t:ℂ)(F:FourierFields):ℂ:=∑i:N,(uvUForce J F i/3-t^4*uvHatQForce J t F i/6)
def uvHatXForce(J:HorCoeff)(t:ℂ)(F:FourierFields)(i:N):ℂ:=projectC (fun j=>uvUForce J F j+t^4*uvHatQForce J t F j) i
def uvHatBAccel(J:HorCoeff)(t:ℂ)(F:FourierFields)(d:TripleC):ℂ:=
  J.D*uvHatBForce J t F+uvFreq J t F*F.b.val-J.ell*F.b.dr-J.Bp*(d.u+d.w)/2
def uvHatXAccel(J:HorCoeff)(t:ℂ)(F:FourierFields)(d:TripleC)(i:N):ℂ:=
  J.D*uvHatXForce J t F i+uvFreq J t F*(F.x i).val-J.ell*(F.x i).dr-J.xp i*(d.u+d.w)/2
def uvHatQAccel(J:HorCoeff)(t:ℂ)(F:FourierFields)(i:N):ℂ:=
  uvFreq J t F*(F.q i).val-J.ellq i*(F.q i).dr-t^2*J.D*J.q i*
    (F.s*F.v.val/(J.A*J.C)+mom F/J.C*((F.t.val-F.z.val)/2+t^2*(-4*F.b.val+2*(F.x i).val)))
theorem actual_uv_hat_bacc(J:HorCoeff)(t s k:ℂ)(a:State15)(d:TripleC):
    uvBAccel J t (stateFields s k (uvWeight t a)) (uvHatLift t (a 1) d)=t^2*uvHatBAccel J t (stateFields s k a) d:=by
  norm_num [uvBAccel,uvHatBAccel,uvBForce,uvHatBForce,uvFreq,uvUForce,uvQForce,uvHatQForce,uvHatLift,uvWeight,stateFields,mom,Fin.sum_univ_three]
  ring
theorem actual_uv_hat_xacc(J:HorCoeff)(t s k:ℂ)(a:State15)(d:TripleC)(i:N):
    uvXAccel J t (stateFields s k (uvWeight t a)) (uvHatLift t (a 1) d) i=t^2*uvHatXAccel J t (stateFields s k a) d i:=by
  fin_cases i <;>norm_num [uvXAccel,uvHatXAccel,uvXForce,uvHatXForce,uvFreq,uvUForce,uvQForce,uvHatQForce,uvHatLift,uvWeight,stateFields,mom,projectC,Fin.sum_univ_three] <;>ring
theorem actual_uv_hat_qacc(J:HorCoeff)(t s k:ℂ)(a:State15)(i:N):
    uvQAccel J t (stateFields s k (uvWeight t a)) i=uvHatQAccel J t (stateFields s k a) i:=by
  fin_cases i <;>norm_num [uvQAccel,uvHatQAccel,uvFreq,uvWeight,stateFields,mom] <;>ring <;>simp
def uvHatRHS(J:HorCoeff)(A G t s k:ℂ)(a:State15):State15:=
  let F:=stateFields s k a
  let d:=uvHatMetric J A G t s k a
  ![-t^2*d.u,-t^2*d.v,-t^2*d.w,
    -2*F.b.val-F.b.dr,-3*F.b.dr-uvHatBAccel J t F d,
    -2*(F.x 0).val-(F.x 0).dr,-3*(F.x 0).dr-uvHatXAccel J t F d 0,
    -2*(F.x 1).val-(F.x 1).dr,-3*(F.x 1).dr-uvHatXAccel J t F d 1,
    -(F.q 0).dr,-(F.q 0).dr-uvHatQAccel J t F 0,
    -(F.q 1).dr,-(F.q 1).dr-uvHatQAccel J t F 1,
    -(F.q 2).dr,-(F.q 2).dr-uvHatQAccel J t F 2]
#print axioms actual_uv_hat_bacc
#print axioms actual_uv_hat_xacc
#print axioms actual_uv_hat_qacc
end AdS5CFT4.Gauge.STULongDual
