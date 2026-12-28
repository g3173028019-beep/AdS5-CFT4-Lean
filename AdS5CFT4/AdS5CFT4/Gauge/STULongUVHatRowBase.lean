import AdS5CFT4.Gauge.STULongUVHatState
/-! Full original ODE coincides with the UV regular singular
operator under the literal inverse-radius chain rule and actual
fifteen weights. No near-boundary differential equation has
been imposed independently of the physical longitudinal EOM. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def uvHatWithD(J:HorCoeff)(t s k:ℂ)(a:State15)(e:TripleC):State15:=
  let F:=stateFields s k a
  ![-t^2*e.u,-t^2*e.v,-t^2*e.w,
    -2*F.b.val-F.b.dr,-3*F.b.dr-uvHatBAccel J t F e,
    -2*(F.x 0).val-(F.x 0).dr,-3*(F.x 0).dr-uvHatXAccel J t F e 0,
    -2*(F.x 1).val-(F.x 1).dr,-3*(F.x 1).dr-uvHatXAccel J t F e 1,
    -(F.q 0).dr,-(F.q 0).dr-uvHatQAccel J t F 0,
    -(F.q 1).dr,-(F.q 1).dr-uvHatQAccel J t F 1,
    -(F.q 2).dr,-(F.q 2).dr-uvHatQAccel J t F 2]
theorem uv_hat_with_d_read(J:HorCoeff)(A G t s k:ℂ)(a:State15):
    uvHatRHS J A G t s k a=uvHatWithD J t s k a (uvHatMetric J A G t s k a):=rfl
end AdS5CFT4.Gauge.STULongDual
