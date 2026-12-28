import Mathlib
/-! Actual charged Wilson F1 half-sheet on global AdS₅×S⁵,
Drukker–Kawamoto hep-th/0604124 Eq.(4.1–4.10).
The solution has angular momentum on S⁵; it is not the
static straight F1 nor a determinant giant. Use the genuine
radial and polar coordinates, and verify the original
second-order Euler equations and first Virasoro integrals. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonRotating

def rho(k s:ℝ):ℝ:=arsinh ((sinh (k*s))⁻¹)
def theta(k s:ℝ):ℝ:=arctan (sinh (k*s))
def vR(k s:ℝ):ℝ:= -k/sinh (k*s)
def vT(k s:ℝ):ℝ:= k/cosh (k*s)

theorem sinhR(k s:ℝ):sinh (rho k s)=(sinh (k*s))⁻¹:=by rw [rho,sinh_arsinh]
theorem coshR{k s:ℝ}(K:0<k)(S:0<s):
    cosh (rho k s)=cosh (k*s)/sinh (k*s):=by
  have P:0<sinh (k*s):=sinh_pos_iff.mpr (mul_pos K S)
  rw [rho,cosh_arsinh,←sqrt_sq (div_nonneg (cosh_pos _).le P.le)]
  congr 1
  field_simp [P.ne']
  nlinarith [cosh_sq_sub_sinh_sq (k*s)]

theorem sqrt_cosh(x:ℝ):sqrt (1+sinh x^2)=cosh x:=by
  rw [←cosh_sq',sqrt_sq (cosh_pos x).le]
theorem sinT(k s:ℝ):sin (theta k s)=tanh (k*s):=by rw [theta,sin_arctan,sqrt_cosh,tanh_eq_sinh_div_cosh]
theorem cosT(k s:ℝ):cos (theta k s)=(cosh (k*s))⁻¹:=by rw [theta,cos_arctan,sqrt_cosh,one_div]

theorem actualR{k s:ℝ}(K:0<k)(S:0<s):HasDerivAt (rho k) (vR k s) s:=by
  have P:0<sinh (k*s):=sinh_pos_iff.mpr (mul_pos K S)
  have C:0<cosh (k*s):=cosh_pos _
  have H:=((Real.hasDerivAt_sinh (k*s)).comp s ((hasDerivAt_id' s).const_mul k)).inv P.ne'
  have J:HasDerivAt (fun z:ℝ=>arsinh ((sinh (k*z))⁻¹))
      ((√(1+(sinh (k*s))⁻¹^2))⁻¹*(-(cosh (k*s)*k)/(sinh (k*s))^2)) s:=by
    simpa [Function.comp_def,mul_one] using (Real.hasDerivAt_arsinh ((sinh (k*s))⁻¹)).comp s H
  unfold rho
  have E:√(1+(sinh (k*s))⁻¹^2)=cosh (k*s)/sinh (k*s):=by
    simpa [rho,cosh_arsinh] using coshR K S
  rw [E] at J
  convert J using 1
  unfold vR
  field_simp [P.ne',C.ne']
  <;>ring

theorem actualT(k s:ℝ):HasDerivAt (theta k) (vT k s) s:=by
  have H:HasDerivAt (fun z:ℝ=>sinh (k*z)) (cosh (k*s)*k) s:=by
    simpa only [Function.comp_def,mul_one] using
      ((Real.hasDerivAt_sinh (k*s)).comp s ((hasDerivAt_id' s).const_mul k))
  have J:=H.arctan
  unfold theta vT
  change HasDerivAt (fun z:ℝ=>arctan (sinh (k*z))) (1/(1+sinh (k*s)^2)*(cosh (k*s)*k)) s at J
  rw [←cosh_sq'] at J
  convert J using 1
  field_simp [(cosh_pos (k*s)).ne']
  <;>ring

theorem Rsecond{k s:ℝ}(K:0<k)(S:0<s):
    HasDerivAt (vR k) (k^2*cosh (rho k s)*sinh (rho k s)) s:=by
  have P:0<sinh (k*s):=sinh_pos_iff.mpr (mul_pos K S)
  have H:=(((Real.hasDerivAt_sinh (k*s)).comp s ((hasDerivAt_id' s).const_mul k)).inv P.ne').const_mul (-k)
  rw [coshR K S,sinhR]
  unfold vR
  convert H using 1
  · funext t;simp only [Function.comp_apply,Pi.inv_apply,div_eq_mul_inv]
  · simp only [Function.comp_apply]
    field_simp [P.ne']

theorem Tsecond(k s:ℝ):
    HasDerivAt (vT k) (-k^2*cos (theta k s)*sin (theta k s)) s:=by
  have C:=cosh_pos (k*s)
  have H:=(((Real.hasDerivAt_cosh (k*s)).comp s ((hasDerivAt_id' s).const_mul k)).inv C.ne').const_mul k
  rw [cosT,sinT,tanh_eq_sinh_div_cosh]
  unfold vT
  convert H using 1
  · funext t;simp only [Function.comp_apply,Pi.inv_apply,div_eq_mul_inv]
  · simp only [Function.comp_apply]
    field_simp [C.ne']

theorem radial_euler{k s:ℝ}(K:0<k)(S:0<s):
    deriv (fun z=>deriv (rho k) z) s=k^2*cosh (rho k s)*sinh (rho k s):=by
  apply HasDerivAt.deriv
  apply (Rsecond K S).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds S] with t T
  exact (actualR K T).deriv

theorem polar_euler(k s:ℝ):
    deriv (fun z=>deriv (theta k) z) s= -k^2*cos (theta k s)*sin (theta k s):=by
  simp_rw [(actualT k _).deriv]
  exact (Tsecond k s).deriv

theorem actual_virasoro{k s:ℝ}(K:0<k)(S:0<s):
    -(deriv (rho k) s)^2+k^2*cosh (rho k s)^2=k^2 ∧
    (deriv (theta k) s)^2+k^2*sin (theta k s)^2=k^2:=by
  rw [(actualR K S).deriv,(actualT k s).deriv]
  have R:vR k s= -k*sinh (rho k s):=by rw [sinhR,vR];ring
  have T:vT k s=k*cos (theta k s):=by rw [cosT,vT];ring
  rw [R,T]
  constructor
  · calc _=k^2*(cosh (rho k s)^2-sinh (rho k s)^2):=by ring
         _=_:=by rw [cosh_sq_sub_sinh_sq,mul_one]
  · calc _=k^2*(sin (theta k s)^2+cos (theta k s)^2):=by ring
         _=_:=by rw [sin_sq_add_cos_sq,mul_one]

#print axioms radial_euler
#print axioms polar_euler
#print axioms actual_virasoro
end AdS5CFT4.Localization.WilsonRotating
