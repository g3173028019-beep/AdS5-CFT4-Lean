import AdS5CFT4.Gauge.ThermalBallMoments
/-! The actual quadratic thermal-ball variational problem. The finite
coefficient of the true polar area expansion has normal momentum
P=(ang³/t³)d+ang³ t². For the explicitly selected polynomial shape
v, P=−2 ang⁵/5 and P′=2t ang³ exactly. Completion of the square and
the original boundary flux proves positivity of the second variation
and minimization of the quadratic functional on regular competitors;
this does not assert nonlinear finite-m global minimality. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Set MeasureTheory
open scoped Interval
def quadraticDensity (t v d:ℝ):ℝ:=
  (ang t)^3*d^2/(2*t^3)+(ang t)^3*(2*t*v+t^2*d)+
    (ang t)^3*t^5*(3+t^2)/8
def jacobiP (t d:ℝ):ℝ:=(ang t)^3*d/t^3+(ang t)^3*t^2
def actualJacobiP (t:ℝ):ℝ:= -2*(ang t)^5/5
theorem jacobi_momentum {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    jacobiP t (shapeD t)=actualJacobiP t:=by
  unfold jacobiP actualJacobiP shapeD
  field_simp [ht.1.ne']
  ring_nf
  have E:=ang_sq ht
  rw [show ang t^5=ang t^3*(ang t)^2 by ring,E]
  ring
theorem jacobi_jet {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt actualJacobiP (2*t*(ang t)^3) t:=by
  unfold actualJacobiP
  apply ((((ang_jet ht).pow 5).const_mul (-2)).div_const 5).congr_deriv
  field_simp [(ang_pos ht).ne'] <;>ring
theorem true_quadratic_density {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    quadraticDensity t (shape t) (shapeD t)=density0 t:=by
  rw [density0_poly ht]
  unfold quadraticDensity shape shapeD moment
  field_simp [ht.1.ne'] <;>ring
theorem square_completion {t:ℝ} (ht:t∈Ioo (0:ℝ) 1) (y dy:ℝ):
    quadraticDensity t y dy-quadraticDensity t (shape t) (shapeD t)=
      (ang t)^3*(dy-shapeD t)^2/(2*t^3)+
      2*t*(ang t)^3*(y-shape t)+actualJacobiP t*(dy-shapeD t):=by
  rw [←jacobi_momentum ht]
  unfold quadraticDensity jacobiP
  ring
theorem boundary_jet {Y:ℝ→ℝ} {t dy:ℝ} (ht:t∈Ioo (0:ℝ) 1) (D:HasDerivAt Y dy t):
    HasDerivAt (fun s=>actualJacobiP s*(Y s-shape s))
      (quadraticDensity t (Y t) dy-quadraticDensity t (shape t) (shapeD t)-
        (ang t)^3*(dy-shapeD t)^2/(2*t^3)) t:=by
  apply ((jacobi_jet ht).fun_mul (D.fun_sub (shape_jet t))).congr_deriv
  rw [square_completion ht]
  ring
theorem quadratic_minimum {Y DY:ℝ→ℝ} (Y0:Y 0=0) (C:ContinuousOn Y (Icc (0:ℝ) 1))
    (D:∀t∈Ioo (0:ℝ) 1,HasDerivAt Y (DY t) t)
    (I:IntervalIntegrable (fun t=>quadraticDensity t (Y t) (DY t)) volume 0 1)
    (J:IntervalIntegrable (fun t=>quadraticDensity t (shape t) (shapeD t)) volume 0 1)
    (K:IntervalIntegrable (fun t=>(ang t)^3*(DY t-shapeD t)^2/(2*t^3)) volume 0 1):
    (∫t in (0:ℝ)..1,quadraticDensity t (shape t) (shapeD t))≤
      ∫t in (0:ℝ)..1,quadraticDensity t (Y t) (DY t):=by
  have H:ContinuousOn (fun t=>actualJacobiP t*(Y t-shape t)) (Icc (0:ℝ) 1):=by
    have P:Continuous actualJacobiP:=by unfold actualJacobiP;exact ((angle_cont.pow 5).const_mul (-2)).div_const 5
    have S:Continuous shape:=by unfold shape;fun_prop
    exact P.continuousOn.mul (C.sub S.continuousOn)
  have T:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one H
    (fun t ht=>boundary_jet ht (D t ht)) ((I.sub J).sub K)
  have F:(∫t in (0:ℝ)..1,quadraticDensity t (Y t) (DY t)-quadraticDensity t (shape t) (shapeD t)-
      (ang t)^3*(DY t-shapeD t)^2/(2*t^3))=0:=by
    rw [T]
    norm_num [actualJacobiP,ang,shape,Y0]
  rw [intervalIntegral.integral_sub (I.sub J) K,intervalIntegral.integral_sub I J] at F
  have K0:0≤∫t in (0:ℝ)..1,(ang t)^3*(DY t-shapeD t)^2/(2*t^3):=by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    unfold ang;positivity [ht.1]
  linarith
#print axioms jacobi_momentum
#print axioms boundary_jet
#print axioms quadratic_minimum
end AdS5CFT4.Gauge.ThermalBall
