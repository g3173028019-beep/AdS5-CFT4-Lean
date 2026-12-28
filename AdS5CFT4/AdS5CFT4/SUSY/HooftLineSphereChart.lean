import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Actual unit two-sphere chart u=(1−cosθ)/2, φ, of the
transverse three real coordinates of a straight line in 4d.
A monopole uses two polar patches, but calculations below are
on the genuine overlap 0<u<1. Measure and angular kinetic
coefficients follow from the embedded derivatives. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.HooftLine
def w(u:ℝ):ℝ:=u*(1-u)
def ρ(u:ℝ):ℝ:=2*sqrt (w u)
def ρd(u:ℝ):ℝ:=(1-2*u)/sqrt (w u)
lemma wpos {u:ℝ}(hu:0<u)(hv:u<1):0<w u:=mul_pos hu (sub_pos.mpr hv)
lemma rho_square {u:ℝ}(hu:0<u)(hv:u<1):ρ u^2=4*w u:=by
 unfold ρ;rw [mul_pow,sq_sqrt (wpos hu hv).le];ring
lemma rho_deriv {u:ℝ}(hu:0<u)(hv:u<1):HasDerivAt ρ (ρd u) u:=by
 have D:HasDerivAt w (1-2*u) u:=by
  unfold w
  convert (hasDerivAt_id u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)) using 1
  · rfl
  · simp;ring
 unfold ρ ρd
 have H:=(D.sqrt (wpos hu hv).ne').const_mul 2
 convert H using 1
 field_simp [(sqrt_pos.2 (wpos hu hv)).ne'] <;>ring
def n(u φ:ℝ):Fin 3→ℝ:=![ρ u*cos φ,ρ u*sin φ,1-2*u]
def nu(u φ:ℝ):Fin 3→ℝ:=![ρd u*cos φ,ρd u*sin φ,-2]
def np(u φ:ℝ):Fin 3→ℝ:=![-ρ u*sin φ,ρ u*cos φ,0]
theorem actual_u_deriv {u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ)(i:Fin 3):
 HasDerivAt (fun x=>n x φ i) (nu u φ i) u:=by
 fin_cases i
 · exact (rho_deriv hu hv).mul_const _
 · exact (rho_deriv hu hv).mul_const _
 · convert (hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id u).const_mul 2) using 1
   · funext x; simp [n,mul_comm]
   · simp [nu,mul_comm]
theorem actual_φ_deriv(u φ:ℝ)(i:Fin 3):HasDerivAt (fun x=>n u x i) (np u φ i) φ:=by
 fin_cases i
 · convert (Real.hasDerivAt_cos φ).const_mul (ρ u) using 1 <;>simp [n,np,mul_comm]
 · convert (Real.hasDerivAt_sin φ).const_mul (ρ u) using 1 <;>simp [n,np,mul_comm]
 · exact hasDerivAt_const _ _
def dot3(a b:Fin 3→ℝ):ℝ:=∑i:Fin 3,a i*b i
lemma trig_split(a φ:ℝ):a*cos φ^2+a*sin φ^2=a:=by
 rw [←mul_add,add_comm (cos φ^2),Real.sin_sq_add_cos_sq,mul_one]
lemma radius_dot {u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):dot3 (n u φ) (n u φ)=1:=by
 simp [dot3,n,Fin.sum_univ_three]
 calc
  _=ρ u^2*cos φ^2+ρ u^2*sin φ^2+(1-2*u)^2:=by ring
  _=1:=by rw [trig_split,rho_square hu hv];unfold w;ring
lemma radial_y_product {u:ℝ}(hu:0<u)(hv:u<1):ρ u*ρd u=2*(1-2*u):=by
 unfold ρ ρd
 field_simp [(sqrt_pos.2 (wpos hu hv)).ne'] <;>ring
lemma radial_u_orth {u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):dot3 (n u φ) (nu u φ)=0:=by
 simp [dot3,n,nu,Fin.sum_univ_three]
 calc
  _=(ρ u*ρd u)*cos φ^2+(ρ u*ρd u)*sin φ^2-2*(1-2*u):=by ring
  _=0:=by rw [trig_split,radial_y_product hu hv];ring
lemma radial_φ_orth(u φ:ℝ):dot3 (n u φ) (np u φ)=0:=by simp [dot3,n,np,Fin.sum_univ_three];ring
lemma tangent_orth(u φ:ℝ):dot3 (nu u φ) (np u φ)=0:=by simp [dot3,nu,np,Fin.sum_univ_three];ring
theorem metric_u {u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):dot3 (nu u φ) (nu u φ)=1/w u:=by
 simp [dot3,nu,Fin.sum_univ_three]
 calc
  _=ρd u^2*cos φ^2+ρd u^2*sin φ^2+4:=by ring
  _=(w u)⁻¹:=by
    rw [trig_split,ρd,div_pow,sq_sqrt (wpos hu hv).le]
    unfold w
    field_simp [hu.ne',(sub_pos.mpr hv).ne'] <;>ring
theorem metric_φ {u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):dot3 (np u φ) (np u φ)=4*w u:=by
 simp [dot3,np,Fin.sum_univ_three]
 calc
  _=ρ u^2*cos φ^2+ρ u^2*sin φ^2:=by ring
  _=_:=by rw [trig_split,rho_square hu hv]
def sphereGram(u φ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 !![dot3 (nu u φ) (nu u φ),dot3 (nu u φ) (np u φ);
   dot3 (np u φ) (nu u φ),dot3 (np u φ) (np u φ)]
lemma dot_symm(a b:Fin 3→ℝ):dot3 a b=dot3 b a:=by simp [dot3,mul_comm]
theorem sphere_det {u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):(sphereGram u φ).det=4:=by
 rw [Matrix.det_fin_two]
 simp [sphereGram,metric_u hu hv,metric_φ hu hv,tangent_orth,dot_symm (np u φ) (nu u φ)]
 field_simp [(wpos hu hv).ne']
theorem sphere_measure {u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):sqrt (sphereGram u φ).det=2:=by
 rw [sphere_det hu hv,show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by positivity)]
#print axioms actual_u_deriv
#print axioms actual_φ_deriv
#print axioms radius_dot
#print axioms radial_u_orth
#print axioms metric_u
#print axioms metric_φ
#print axioms sphere_measure
end AdS5CFT4.SUSY.HooftLine
