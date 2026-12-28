import AdS5CFT4.Gauge.STULongDualField
/-! Physical finite-k longitudinal coupling at the level of the
actual dual sigma model. The matter Hessian is not diagonal:
log-volume B, each Cartan scalar x_i, and the three axions with
background spatial gradient q_i enter the same linearized equations.
We differentiate their measured couplings and scalar force, before
using any static black-brane equation of state. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset
open scoped BigOperators
def U(L B x:ℝ):ℝ:=4/L^2*exp (-4*B-x)
theorem Yvar(B x dB dx:ℝ):HasDerivAt (fun ε:ℝ=>Y (B+ε*dB) (x+ε*dx)) (Y B x*(-4*dB+2*dx)) 0:=by
  unfold Y
  have A:=((hasDerivAt_id' (0:ℝ)).mul_const dB).const_add B
  have B0:=((hasDerivAt_id' (0:ℝ)).mul_const dx).const_add x
  apply (((A.const_mul (-4)).add (B0.const_mul 2)).exp).congr_deriv
  simp <;>ring
theorem Uvar(L B x dB dx:ℝ):HasDerivAt (fun ε:ℝ=>U L (B+ε*dB) (x+ε*dx)) (U L B x*(-4*dB-dx)) 0:=by
  unfold U
  have A:=((hasDerivAt_id' (0:ℝ)).mul_const dB).const_add B
  have B0:=((hasDerivAt_id' (0:ℝ)).mul_const dx).const_add x
  apply ((((A.const_mul (-4)).sub B0).exp).const_mul (4/L^2)).congr_deriv
  simp <;>ring
-- Lorentzian normal event, background ∂zθ=q, no time/radial gradient.
def metricInverseZ(zz ε:ℝ):ℝ:=1/(1+ε*zz)
def θsqPert(q dt dr dz tt zz tz ε:ℝ):ℝ:=
  -- exact inverse of actual (t,z) metric block and untouched r row
  let den:=- (1+ε*tt)*(1+ε*zz)-(ε*tz)^2
  ((1+ε*zz)/den)*(ε*dt)^2+2*(-ε*tz/den)*(ε*dt)*(q+ε*dz)+
    (-(1+ε*tt)/den)*(q+ε*dz)^2+(ε*dr)^2
theorem theta_norm_zero(q dt dr dz tt zz tz:ℝ):θsqPert q dt dr dz tt zz tz 0=q^2:=by simp [θsqPert]
theorem theta_norm_jet(q dt dr dz tt zz tz:ℝ):
    HasDerivAt (θsqPert q dt dr dz tt zz tz) (2*q*dz-zz*q^2) 0:=by
  let T:=fun ε:ℝ=>1+ε*tt
  let Z:=fun ε:ℝ=>1+ε*zz
  let C:=fun ε:ℝ=>ε*tz
  let A:=fun ε:ℝ=>ε*dt
  let R:=fun ε:ℝ=>ε*dr
  let P:=fun ε:ℝ=>q+ε*dz
  have Tj:HasDerivAt T tt 0:=by simpa [T] using ((hasDerivAt_id' 0).mul_const tt).const_add 1
  have Zj:HasDerivAt Z zz 0:=by simpa [Z] using ((hasDerivAt_id' 0).mul_const zz).const_add 1
  have Cj:HasDerivAt C tz 0:=by simpa [C] using (hasDerivAt_id' 0).mul_const tz
  have Aj:HasDerivAt A dt 0:=by simpa [A] using (hasDerivAt_id' 0).mul_const dt
  have Rj:HasDerivAt R dr 0:=by simpa [R] using (hasDerivAt_id' 0).mul_const dr
  have Pj:HasDerivAt P dz 0:=by simpa [P] using ((hasDerivAt_id' 0).mul_const dz).const_add q
  have D:=((Tj.mul Zj).neg.sub (Cj.pow 2))
  have D0:(-(T*Z)-C^2) 0≠0:=by norm_num [T,Z,C,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.neg_apply]
  have J0:=((Zj.div D D0).mul (Aj.pow 2))
  have J1:=(((Cj.neg.div D D0).const_mul 2).mul Aj).mul Pj
  have J2:=(Tj.neg.div D D0).mul (Pj.pow 2)
  convert (((J0.add J1).add J2).add (Rj.pow 2)) using 1
  · funext t;unfold θsqPert T Z C A R P
    simp only [Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.sub_apply,Pi.pow_apply,Pi.div_apply]
    ring
  · simp [T,Z,C,A,R,P];ring
def chargeForce(L B x q:ℝ):ℝ:=Y B x*q^2+U L B x
def variedForce(L B x q dB dx dt dr dz tt zz tz ε:ℝ):ℝ:=
  Y (B+ε*dB) (x+ε*dx)*θsqPert q dt dr dz tt zz tz ε+U L (B+ε*dB) (x+ε*dx)
theorem actual_charge_force_jet(L B x q dB dx dt dr dz tt zz tz:ℝ):
    HasDerivAt (variedForce L B x q dB dx dt dr dz tt zz tz)
      (Y B x*(2*q*dz+q^2*(-4*dB+2*dx-zz))+U L B x*(-4*dB-dx)) 0:=by
  unfold variedForce
  apply (((Yvar B x dB dx).mul (theta_norm_jet q dt dr dz tt zz tz)).add (Uvar L B x dB dx)).congr_deriv
  simp [theta_norm_zero];ring
-- The breathing Einstein equation reads □B=Σ(U/3−Y q²/6).
def variedBreathing(L B x q dB dx dt dr dz tt zz tz ε:ℝ):ℝ:=
  U L (B+ε*dB) (x+ε*dx)/3-Y (B+ε*dB) (x+ε*dx)*θsqPert q dt dr dz tt zz tz ε/6
theorem actual_breathing_force_jet(L B x q dB dx dt dr dz tt zz tz:ℝ):
    HasDerivAt (variedBreathing L B x q dB dx dt dr dz tt zz tz)
      (U L B x*(-4*dB-dx)/3-Y B x*(2*q*dz+q^2*(-4*dB+2*dx-zz))/6) 0:=by
  unfold variedBreathing
  apply (((Uvar L B x dB dx).div_const 3).sub
    (((Yvar B x dB dx).mul (theta_norm_jet q dt dr dz tt zz tz)).div_const 6)).congr_deriv
  simp [theta_norm_zero];ring
#print axioms actual_charge_force_jet
#print axioms actual_breathing_force_jet
end AdS5CFT4.Gauge.STULongDual
