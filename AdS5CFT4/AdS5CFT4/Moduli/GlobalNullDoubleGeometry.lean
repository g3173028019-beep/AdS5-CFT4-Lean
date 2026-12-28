import AdS5CFT4.Perturbative.D3BMNLimit
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Genuine global AdS5×S5 null geodesic with two rotating spherical
directions. Use y=sinh²ρ for the global AdS radius, and the actual round
S³ and S⁵ great circles. The original global metric was independently
pulled back from the ambient quadrics and the D3 throat in D3BMNLimit.
No new metric inferred from the expected periodic orbit. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalNull
open Real AdS5CFT4.Perturbative.Penrose
open scoped BigOperators

def circle3 (φ:ℝ) : Four := ![cos φ,sin φ,0,0]
def circle3V (φ dφ:ℝ) : Four := ![-sin φ*dφ,cos φ*dφ,0,0]

theorem circle3_unit (φ:ℝ):d4 (circle3 φ) (circle3 φ)=1:=by
  simp [d4,circle3,Fin.sum_univ_four]
  nlinarith [sin_sq_add_cos_sq φ]

theorem circle3_tangent (φ dφ:ℝ):d4 (circle3 φ) (circle3V φ dφ)=0:=by
  simp [d4,circle3,circle3V,Fin.sum_univ_four]
  ring

theorem circle3_pair (φ dφ eφ:ℝ):d4 (circle3V φ dφ) (circle3V φ eφ)=dφ*eφ:=by
  simp [d4,circle3V,Fin.sum_univ_four]
  linear_combination (dφ*eφ)*(sin_sq_add_cos_sq φ)

theorem circle3_jet (φ:ℝ):HasDerivAt circle3 (circle3V φ 1) φ:=by
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · simpa [circle3,circle3V] using! hasDerivAt_cos φ
  · simpa [circle3,circle3V] using! hasDerivAt_sin φ
  · simpa [circle3,circle3V] using! hasDerivAt_const φ (0:ℝ)
  · simpa [circle3,circle3V] using! hasDerivAt_const φ (0:ℝ)

theorem circle3_second (φ:ℝ):HasDerivAt (fun t ↦ circle3V t 1) (-(circle3 φ)) φ:=by
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · simpa [circle3,circle3V,Pi.neg_apply] using! (hasDerivAt_sin φ).neg
  · simpa [circle3,circle3V,Pi.neg_apply] using! hasDerivAt_cos φ
  · simpa [circle3,circle3V,Pi.neg_apply] using! hasDerivAt_const φ (0:ℝ)
  · simpa [circle3,circle3V,Pi.neg_apply] using! hasDerivAt_const φ (0:ℝ)

def rho(y:ℝ):ℝ:=arsinh (sqrt y)
def rhoRate(y dy:ℝ):ℝ:=dy/(2*sqrt y*sqrt (1+y))

theorem rho_jet {y:ℝ}(yp:0<y):
    HasDerivAt rho (1/(2*sqrt y*sqrt (1+y))) y:=by
  have H:=(hasDerivAt_arsinh (sqrt y)).comp y (hasDerivAt_sqrt yp.ne')
  apply H.congr_deriv
  rw [Real.sq_sqrt yp.le]
  ring

theorem actual_rho_path {Y:ℝ→ℝ}{dy s:ℝ}(h:HasDerivAt Y dy s)(yp:0<Y s):
    HasDerivAt (fun t ↦ rho (Y t)) (rhoRate (Y s) dy) s:=by
  apply ((rho_jet yp).comp s h).congr_deriv
  unfold rhoRate
  ring

def motionJet(y φ dt dy dφ dψ:ℝ):GlobalVel:=
    ⟨dt,dψ,rhoRate y dy,0,circle3V φ dφ,0⟩

/-- Actual original global product kinetic bilinear after the angular
great-circle restriction and actual y-coordinate radial jet. The
universal L² multiplies all terms, so the affine dynamics below may
divide it out once. -/
theorem actual_global_bilinear {y:ℝ}(yp:0<y)(L φ dt dy dφ dψ et ey eφ eψ:ℝ):
    global L (rho y) 0 (motionJet y φ dt dy dφ dψ) (motionJet y φ et ey eφ eψ)=
      L^2*(-(1+y)*dt*et+dy*ey/(4*y*(1+y))+y*dφ*eφ+dψ*eψ):=by
  have hRad : rhoRate y dy*rhoRate y ey = dy*ey/(4*y*(1+y)) := by
    unfold rhoRate
    rw [div_mul_div_comm]
    congr 1
    calc
      _ = 4*(sqrt y)^2*(sqrt (1+y))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt yp.le,Real.sq_sqrt (by positivity : 0≤1+y)]
  unfold global motionJet rho
  simp only [cosh_arsinh,sinh_arsinh,Real.sq_sqrt yp.le,
    Real.sq_sqrt (by positivity:0≤1+y),cos_zero,sin_zero,zero_pow (by norm_num:2≠0),
    circle3_pair,one_pow,one_mul,zero_mul,mul_zero,add_zero]
  rw [hRad]
  ring

/-- Normalized original geodesic action, dividing by the common
positive L², with y=sinh²ρ and both angular velocities independent. -/
def lag(y dt dy dφ dψ:ℝ):ℝ:=
    (-(1+y)*dt^2+dy^2/(4*y*(1+y))+y*dφ^2+dψ^2)/2
def energy(y dt:ℝ):ℝ:=(1+y)*dt
def spin3(y dφ:ℝ):ℝ:=y*dφ
def spin5(dψ:ℝ):ℝ:=dψ
def radialP(y dy:ℝ):ℝ:=dy/(4*y*(1+y))
def radialForce(y dt dy dφ:ℝ):ℝ:=
  -dt^2/2+dφ^2/2-(1+2*y)*dy^2/(8*y^2*(1+y)^2)

theorem actual_lag {y L:ℝ}(yp:0<y)(Lp:0<L)(φ dt dy dφ dψ:ℝ):
    global L (rho y) 0 (motionJet y φ dt dy dφ dψ) (motionJet y φ dt dy dφ dψ)/(2*L^2)
      =lag y dt dy dφ dψ:=by
  rw [actual_global_bilinear yp]
  unfold lag
  field_simp [Lp.ne',yp.ne',(show 1+y≠0 by positivity)] <;>ring

theorem energy_jet(y dt dy dφ dψ:ℝ):
    HasDerivAt (fun t ↦ lag y t dy dφ dψ) (-energy y dt) dt:=by
  have P:=((hasDerivAt_id dt).pow 2).const_mul (-(1+y))
  have H:=(((P.add_const (dy^2/(4*y*(1+y)))).add_const (y*dφ^2)).add_const (dψ^2)).div_const 2
  apply H.congr_deriv
  unfold energy
  simp;ring

theorem spin3_jet(y dt dy dφ dψ:ℝ):
    HasDerivAt (fun v ↦ lag y dt dy v dψ) (spin3 y dφ) dφ:=by
  have P:=((hasDerivAt_id dφ).pow 2).const_mul y
  have H:=((P.const_add (-(1+y)*dt^2+dy^2/(4*y*(1+y)))).add_const (dψ^2)).div_const 2
  apply H.congr_deriv
  unfold spin3
  simp;ring

theorem spin5_jet(y dt dy dφ dψ:ℝ):
    HasDerivAt (fun v ↦ lag y dt dy dφ v) (spin5 dψ) dψ:=by
  have H:=(((hasDerivAt_id dψ).pow 2).const_add
    (-(1+y)*dt^2+dy^2/(4*y*(1+y))+y*dφ^2)).div_const 2
  apply H.congr_deriv
  unfold spin5
  simp

theorem radial_velocity_jet(y dt dy dφ dψ:ℝ):
    HasDerivAt (fun v ↦ lag y dt v dφ dψ) (radialP y dy) dy:=by
  have P:=(((hasDerivAt_id dy).pow 2).div_const (4*y*(1+y))).const_add (-(1+y)*dt^2)
  have H:=((P.add_const (y*dφ^2)).add_const (dψ^2)).div_const 2
  apply H.congr_deriv
  unfold radialP
  simp;ring

theorem radial_coeff_jet {y:ℝ}(yp:0<y):
    HasDerivAt (fun v:ℝ ↦ 1/(4*v*(1+v)))
      (-(1+2*y)/(4*y^2*(1+y)^2)) y:=by
  have P:=((hasDerivAt_id y).const_mul 4).mul ((hasDerivAt_id y).const_add 1)
  have H:=(hasDerivAt_const y 1).div P (show 4*y*(1+y)≠0 by positivity)
  apply H.congr_deriv
  simp only [id_eq,one_mul,mul_one,Pi.mul_apply]
  field_simp [yp.ne',(show 1+y≠0 by positivity)] <;>ring

theorem radial_position_jet {y:ℝ}(yp:0<y)(dt dy dφ dψ:ℝ):
    HasDerivAt (fun v ↦ lag v dt dy dφ dψ) (radialForce y dt dy dφ) y:=by
  have P:=((hasDerivAt_id y).const_add 1).const_mul (-dt^2)
  have Q:=(radial_coeff_jet yp).const_mul (dy^2)
  have S:=(hasDerivAt_id y).mul_const (dφ^2)
  have H:=(((P.fun_add Q).fun_add S).add_const (dψ^2)).div_const 2
  convert H using 1
  · funext t
    change (-(1+t)*dt^2+dy^2/(4*t*(1+t))+t*dφ^2+dψ^2)/2 =
      (-dt^2*(1+t)+dy^2*(1/(4*t*(1+t)))+t*dφ^2+dψ^2)/2
    ring
  · unfold radialForce
    field_simp [yp.ne',(show 1+y≠0 by positivity)] <;>ring

#print axioms actual_global_bilinear
#print axioms actual_lag
#print axioms energy_jet
#print axioms radial_position_jet
end AdS5CFT4.Moduli.GlobalNull
