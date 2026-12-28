import AdS5CFT4.Moduli.SphereSTUOneGeometry
import AdS5CFT4.Moduli.D3PhaseBoundary
/-! Actual ingoing coordinate jet and charged spherical horizon.
The positive angular radius is rH^(1/6). The round S³ measure
and its physical area are reused, not planar area-density input. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUOne
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

def ingoingJac(L m q r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  !![1,-R q r^3/f L m q r,0,0,0;
      0,1,0,0,0;
      0,0,1,0,0;
      0,0,0,1,0;
      0,0,0,0,1]
theorem actual_ingoing_pullback{L m q r:ℝ}(F:f L m q r≠0):
    (ingoingJac L m q r).transpose * staticGram L m q r * ingoingJac L m q r=
      efGram L m q r:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,ingoingJac,staticGram,efGram,timeCoeff,radialCoeff,radiusSq]
  all_goals field_simp [F,(R_pos q r).ne'] <;>ring

theorem R_jet{q r:ℝ}(qp:0≤q)(rp:0<r):
    HasDerivAt (R q) (R q r*(-2*q/r^3)/(6*H q r)) r:=by
  apply ((((H_jet q rp).log (H_pos qp rp).ne').div_const 6).exp).congr_deriv
  unfold R
  field_simp [(H_pos qp rp).ne'] <;>ring

theorem horizon_quadratic_jet{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q):
    HasDerivAt (fun r=>-timeCoeff L (mAt L q h) q r)
       ((2*mAt L q h/h^3+2*h/L^2)/R q h^4) h:=by
  have d:=((f_jet L (mAt L q h) q hp).fun_div ((R_jet qp hp).fun_pow 4) (pow_ne_zero 4 (R_pos q h).ne'))
  convert d using 1
  · funext r;simp [timeCoeff,neg_div]
  · rw [horizon_zero Lp hp]
    field_simp [(R_pos q h).ne'] <;>ring

/-- Nonaffinity Γ^v_vv in this v,r block at the Killing horizon:
one half inverse g^(vr) times ∂r(−g_vv); g_rr=0. -/
def surfaceGravity(L h q:ℝ):ℝ:=R q h/2*deriv (fun r=>-timeCoeff L (mAt L q h) q r) h
def temperature(L h q:ℝ):ℝ:=(mAt L q h/h^3+h/L^2)/(2*Real.pi*sqrt (H q h))
def entropy(G h q:ℝ):ℝ:=Real.pi^2*h^3*sqrt (H q h)/(2*G)
theorem surface_gravity_temperature{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q):
    surfaceGravity L h q=2*Real.pi*temperature L h q:=by
  unfold surfaceGravity temperature
  rw [(horizon_quadratic_jet Lp hp qp).deriv,←R_cube qp hp]
  field_simp [(R_pos q h).ne',pi_ne_zero] <;>ring

theorem angular_radius_positive{h q:ℝ}(hp:0<h):0<R q h*h:=mul_pos (R_pos q h) hp

theorem actual_sphere_volume{h q:ℝ}(hp:0<h)(qp:0≤q):
    ∫ _:Global.S3,(R q h*h)^3 ∂Global.area3=2*Real.pi^2*h^3*sqrt (H q h):=by
  simp [Global.unit3_area,smul_eq_mul,mul_pow,R_cube qp hp]
  ring
theorem actual_entropy{h q:ℝ}(hp:0<h)(qp:0≤q)(G:ℝ):
    (∫ _:Global.S3,(R q h*h)^3 ∂Global.area3)/(4*G)=entropy G h q:=by
  rw [actual_sphere_volume hp qp]
  unfold entropy
  ring

theorem temperature_positive{L h q:ℝ}(Lp:0<L)(hp:0<h)(qp:0≤q):
    0<temperature L h q:=by
  have M:0<mAt L q h:=by unfold mAt;positivity
  unfold temperature
  positivity [sqrt_pos.mpr (H_pos qp hp)]

#print axioms actual_ingoing_pullback
#print axioms surface_gravity_temperature
#print axioms actual_entropy
end AdS5CFT4.Moduli.SphereSTUOne
