import AdS5CFT4.Moduli.EqualSpinKerrCausal
import AdS5CFT4.Moduli.D3GlobalProfile
/-! Actual equal-spin outer horizon bolt coefficients and induced
area, using the Lorentzian corotating Rindler time-radial plane.
The temperature readout uses the standard local Rindler continuation
of a nonextremal Killing horizon, not a global real Euclidean Kerr
metric asserted without analytic continuation. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualSpin
open Real Set Filter MeasureTheory Matrix
open scoped BigOperators Topology Matrix

def boltX(u s:ℝ):ℝ:=u+s^2
def radialBolt(L u w s:ℝ):ℝ:=L^2*boltX u s/quadratic u w (boltX u s)
def timeBolt(u w s:ℝ):ℝ:=(1+(1-w^2)*(boltX u s+u))/boltX u s
theorem actual_radial_bolt {L u w s:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(sp:s≠0):
    L^2/(4*boltX u s*lapse u w (boltX u s))*(2*s)^2=radialBolt L u w s:=by
  have x:0<boltX u s:=by unfold boltX;positivity
  have ux:u<boltX u s:=by unfold boltX;exact lt_add_of_pos_right _ (sq_pos_of_ne_zero sp)
  have p:=exterior_positive up d ux
  rw [lapse_factor up d x.ne']
  unfold radialBolt
  have Q:quadratic u w (boltX u s)≠0:=by
    intro h
    rw [lapse_factor up d x.ne',h,mul_zero,zero_div] at p
    exact (lt_irrefl 0) p
  have e:boltX u s-u=s^2:=by unfold boltX;ring
  rw [e]
  field_simp [x.ne',Q,sp]
  <;>ring

theorem actual_time_bolt {u w s:ℝ}(up:0<u)(d:0<nonext u w)(sp:s≠0):
    -generatorNorm u w (boltX u s)/s^2=timeBolt u w s:=by
  have x:0<boltX u s:=by unfold boltX;positivity
  rw [generator_norm_factor up d x]
  unfold timeBolt
  rw [show boltX u s-u=s^2 by unfold boltX;ring]
  field_simp [x.ne',sp]
  <;>ring

theorem radialBolt_zero {L u w:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w):
    radialBolt L u w 0=L^2*cap u w/((1+u)*nonext u w):=by
  unfold radialBolt boltX
  norm_num
  rw [horizon_quadratic up d]
  field_simp [up.ne',cap_nonzero d,d.ne',show 1+u≠0 by positivity]
  <;>ring

theorem timeBolt_zero {u w:ℝ}:timeBolt u w 0=nonext u w/u:=by
  unfold timeBolt boltX nonext
  norm_num
  ring

def surfaceGravity(L u w:ℝ):ℝ:=sqrt (timeBolt u w 0/radialBolt L u w 0)
def temperature(L u w:ℝ):ℝ:=surfaceGravity L u w/(2*π)

theorem surface_gravity_actual {L u w:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w):
    surfaceGravity L u w=nonext u w*sqrt ((1+u)/cap u w)/(L*sqrt u):=by
  have c:=cap_positive d
  have h:0<(1+u)/cap u w:=div_pos (by positivity) c
  unfold surfaceGravity
  rw [radialBolt_zero lp up d,timeBolt_zero]
  have e:nonext u w/u/(L^2*cap u w/((1+u)*nonext u w))=
      (nonext u w*sqrt ((1+u)/cap u w)/(L*sqrt u))^2:=by
    rw [div_pow,mul_pow,mul_pow,sq_sqrt h.le,sq_sqrt up.le]
    field_simp [lp.ne',up.ne',c.ne',d.ne',show 1+u≠0 by positivity]
    <;>ring
  rw [e,sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]

theorem temperature_actual {L u w:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w):
    temperature L u w=nonext u w*sqrt ((1+u)/cap u w)/(2*π*L*sqrt u):=by
  unfold temperature
  rw [surface_gravity_actual lp up d]
  ring

/-- Horizon cross-section in the actual three-direction quaternion
orthonormal frame. The squashed fiber is one of the original three
unit sphere directions. -/
def inducedAngular(L u w:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  diagonal ![L^2*u*squashing u w u,L^2*u,L^2*u]
def localArea(L u w:ℝ):ℝ:=L^3*u*sqrt u*sqrt (squashing u w u)
theorem actual_angular_areaSq {L u w:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w):
    (localArea L u w)^2=(inducedAngular L u w).det:=by
  unfold localArea inducedAngular
  rw [det_diagonal]
  simp only [Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_zero,mul_one]
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (squashing_positive up d).le,sq_sqrt up.le]
  ring
def horizonArea(L u w:ℝ):ℝ:=∫_:Global.S3,localArea L u w ∂Global.area3
def entropy(L G u w:ℝ):ℝ:=horizonArea L u w/(4*G)
theorem horizon_area_actual {L u w:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w):
    horizonArea L u w=2*π^2*L^3*u*sqrt u*sqrt ((1+u)/cap u w):=by
  unfold horizonArea
  rw [integral_const]
  change Global.area3.real univ*localArea L u w=_
  rw [Global.unit3_area]
  unfold localArea
  rw [horizon_squashing up d]
  ring

#print axioms actual_radial_bolt
#print axioms actual_time_bolt
#print axioms surface_gravity_actual
#print axioms actual_angular_areaSq
#print axioms horizon_area_actual
end AdS5CFT4.Moduli.EqualSpin
