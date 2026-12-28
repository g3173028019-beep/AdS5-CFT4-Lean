import AdS5CFT4.Gauge.FLRWConformalSymplectic
/-! Actual source-free Abelian/linearized Maxwell on curved FLRW.
The selected transverse gauge potential has only spatial component
A₂=q(t)cos(kx₁). Its curvature is the original curl and Maxwell's
equation is the actual metric-raised antisymmetric density
divergence, not an imposed oscillator. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear (shift)
open AdS5CFT4.Gauge.IIBLinear.GL.Static (diag_inv diagField)

def vectorPotential(q:ℝ→ℝ)(k:ℝ)(x:X4)(i:Ix4):ℝ:=if i=2 then realMode q k x else 0
def curvature(q:ℝ→ℝ)(k:ℝ)(x:X4)(i j:Ix4):ℝ:=
  scalarPart (fun y=>vectorPotential q k y j) x i-scalarPart (fun y=>vectorPotential q k y i) x j

theorem actual_curvature {q u:ℝ→ℝ}(dq:∀t,HasDerivAt q (u t) t)(k:ℝ)(x:X4)(i j:Ix4):
    curvature q k x i j=
      (if j=2 then modePart q u k x i else 0)-(if i=2 then modePart q u k x j else 0):=by
  have E(i j:Ix4):scalarPart (fun y=>vectorPotential q k y j) x i=
      if j=2 then modePart q u k x i else 0:=by
    by_cases h:j=2
    · simp only [vectorPotential,h,if_true]
      exact actual_mode_part dq k x i
    · simp [vectorPotential,h,scalarPart]
  rw [curvature,E,E]

def spacetimeVolume(a:ℝ→ℝ)(x:X4):ℝ:=sqrt (-(frwMetric a x).det)
theorem actual_spacetime_volume {a:ℝ→ℝ}{x:X4}(ap:0<a (x 0)):
    spacetimeVolume a x=a (x 0)^3:=by
  unfold spacetimeVolume frwMetric diagField
  rw [Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ,frwDiag]
  rw [show (a (x 0)^2)^3=(a (x 0)^3)^2 by ring,
    Real.sqrt_sq_eq_abs,abs_of_pos (by positivity)]

def raisedCurvature(a q:ℝ→ℝ)(k:ℝ)(x:X4)(i j:Ix4):ℝ:=
  ∑b:Ix4,∑c:Ix4,(frwMetric a x)⁻¹ i b*(frwMetric a x)⁻¹ j c*curvature q k x b c
def maxwellDensity(a q:ℝ→ℝ)(k:ℝ)(x:X4)(i j:Ix4):ℝ:=
  spacetimeVolume a x*raisedCurvature a q k x i j

def densityModel(a q u:ℝ→ℝ)(k:ℝ)(x:X4)(i j:Ix4):ℝ:=
  if i=0∧j=2 then -a (x 0)*u (x 0)*cos (k*x 1)
  else if i=2∧j=0 then a (x 0)*u (x 0)*cos (k*x 1)
  else if i=1∧j=2 then -k*q (x 0)*sin (k*x 1)/a (x 0)
  else if i=2∧j=1 then k*q (x 0)*sin (k*x 1)/a (x 0) else 0

theorem actual_maxwell_density {a q u:ℝ→ℝ}{x:X4}(ap:0<a (x 0))
    (dq:∀t,HasDerivAt q (u t) t)(k:ℝ)(i j:Ix4):
    maxwellDensity a q k x i j=densityModel a q u k x i j:=by
  have hn(b:Ix4):frwDiag a x b≠0:=by by_cases h:b=0 <;>simp [frwDiag,h,ap.ne']
  have ID:(frwMetric a x)⁻¹=Matrix.diagonal (fun b=>(frwDiag a x b)⁻¹):=diag_inv _ _ hn
  unfold maxwellDensity raisedCurvature
  rw [actual_spacetime_volume ap,ID]
  simp_rw [actual_curvature dq]
  fin_cases i <;>fin_cases j <;>
    norm_num [Fin.sum_univ_succ,Matrix.diagonal_apply,frwDiag,modePart,densityModel] <;>
    field_simp [ap.ne'] <;>ring

def originalMaxwell(a q:ℝ→ℝ)(k:ℝ)(x:X4)(j:Ix4):ℝ:=
  ∑i:Ix4,scalarPart (fun y=>maxwellDensity a q k y i j) x i

theorem actual_maxwell_equation {a v q u:ℝ→ℝ}(ap:∀t,0<a t)
    (dq:∀t,HasDerivAt q (u t) t){x:X4}{b:ℝ}
    (da:HasDerivAt a (v (x 0)) (x 0))(du:HasDerivAt u b (x 0))(k:ℝ)(j:Ix4):
    originalMaxwell a q k x j=
      if j=2 then -(a (x 0)*b+v (x 0)*u (x 0)+k^2*q (x 0)/a (x 0))*cos (k*x 1)
      else 0:=by
  unfold originalMaxwell
  simp_rw [actual_maxwell_density (ap _) dq]
  have A:HasDerivAt (fun y=>a y*u y)
      (v (x 0)*u (x 0)+a (x 0)*b) (x 0+0):=by simpa using da.fun_mul du
  have T:=((A.comp_const_add (x 0) 0).neg).mul_const (cos (k*x 1))
  have S:HasDerivAt (fun z:ℝ=>-k*q (x 0)*sin (k*(x 1+z))/a (x 0))
      (-k^2*q (x 0)*cos (k*x 1)/a (x 0)) 0:=by
    have E:=((((hasDerivAt_id' (0:ℝ)).const_add (x 1)).const_mul k).sin).const_mul (-k*q (x 0))
    apply (E.div_const (a (x 0))).congr_deriv
    simp only [add_zero,mul_one]
    ring
  have AA:deriv (fun y=>a (x 0+y)*u (x 0+y)) 0=v (x 0)*u (x 0)+a (x 0)*b:=
    (A.comp_const_add (x 0) 0).deriv
  have SS:deriv (fun y:ℝ=>sin (k*x 1+k*y)) 0=k*cos (k*x 1):=by
    have D:=(((hasDerivAt_id' (0:ℝ)).const_mul k).const_add (k*x 1)).sin
    simpa only [mul_zero,add_zero,mul_one,mul_comm] using D.deriv
  have SS':deriv (fun y:ℝ=>sin (k*(x 1+y))) 0=k*cos (k*x 1):=by simpa only [mul_add] using SS
  fin_cases j <;>simp [Fin.sum_univ_succ,scalarPart,densityModel,shift,AA,SS,SS'] <;>ring

#print axioms actual_curvature
#print axioms actual_spacetime_volume
#print axioms actual_maxwell_density
#print axioms actual_maxwell_equation
end AdS5CFT4.Gauge.FLRW
