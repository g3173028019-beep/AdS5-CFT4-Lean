import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-! # Four-dimensional transverse eikonal current and rapidity phase
The physical null Wilson directions are antipodal; the emitted massless
momentum is in rapidity/polar coordinates. The on-shell Jacobian gives
d³k/(2k⁰)=r/2 dr dy dφ before the (2π)^−3 normalization.
The planar adjacency C_A=N normalization is that of the CP3 actual SU(N)
double commutator, not a replaceable free phenomenological coefficient.
This veto exponent is separately compared with the genuine recoil
radiator in BackToBackSudakov. -/
open Real Matrix
noncomputable section
namespace AdS5CFT4.SUSY.RecoilEikonal
abbrev V:=Fin 4→ℝ
def dot(a b:V):ℝ:= -a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3
def p(E:ℝ):V:=![E,0,0,E]
def q(E:ℝ):V:=![E,0,0,-E]
def k(r y φ:ℝ):V:=![r*cosh y,r*cos φ,r*sin φ,r*sinh y]
theorem nulls(E r y φ:ℝ):dot (p E) (p E)=0 ∧ dot (q E) (q E)=0 ∧ dot (k r y φ) (k r y φ)=0:=by
  constructor
  · simp [dot,p]
  constructor
  · simp [dot,q]
  · simp [dot,k];linear_combination (norm:=ring_nf) r^2*(sin_sq_add_cos_sq φ)-r^2*(cosh_sq_sub_sinh_sq y)
theorem products(E r y φ:ℝ):
    dot (p E) (q E)= -2*E^2 ∧ dot (p E) (k r y φ)= -E*r*exp (-y) ∧ dot (q E) (k r y φ)= -E*r*exp y:=by
  have X:cosh y-sinh y=exp (-y):=by rw [cosh_eq,sinh_eq];ring
  have Y:cosh y+sinh y=exp y:=by rw [cosh_eq,sinh_eq];ring
  simp [dot,p,q,k];constructor
  · ring
  constructor
  · rw [←X];ring
  · rw [←Y];ring
def current(E r y φ:ℝ):V:=fun i↦p E i/dot (p E) (k r y φ)-q E i/dot (q E) (k r y φ)
theorem transverse {E r:ℝ}(he:E≠0)(hr:r≠0)(y φ:ℝ):
    dot (current E r y φ) (k r y φ)=0 ∧ dot (current E r y φ) (current E r y φ)=4/r^2:=by
  obtain ⟨A,B,C⟩:=products E r y φ
  have P:dot (p E) (k r y φ)≠0:=by rw [B];exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr he) hr) (exp_pos _).ne'
  have Q:dot (q E) (k r y φ)≠0:=by rw [C];exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr he) hr) (exp_pos _).ne'
  have L:exp (-y)*exp y=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
  have linear(v w k:V)(u z:ℝ):
      dot (fun i↦v i/u-w i/z) k=dot v k/u-dot w k/z:=by unfold dot;dsimp;ring
  have S:dot (current E r y φ) (current E r y φ)=4*E^2/(dot (p E) (k r y φ)*dot (q E) (k r y φ)):=by
    let U:=dot (p E) (k r y φ)
    let W:=dot (q E) (k r y φ)
    change dot (fun i↦p E i/U-q E i/W) (fun i↦p E i/U-q E i/W)=4*E^2/(U*W)
    simp [dot,p,q]
    ring
  constructor
  · unfold current;rw [linear,div_self P,div_self Q,sub_self]
  · rw [S,B,C]
    have K:(-E*r*exp (-y))*(-E*r*exp y)=E^2*r^2:=by
      calc _=E^2*r^2*(exp (-y)*exp y):=by ring
           _=_:=by rw [L,mul_one]
    rw [K];field_simp [he,hr]

def jac(r y φ:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![cos φ,-r*sin φ,0;sin φ,r*cos φ,0;sinh y,0,r*cosh y]
theorem jacobian(r y φ:ℝ):(jac r y φ).det=r^2*cosh y:=by
  rw [Matrix.det_fin_three];simp [jac];linear_combination (norm:=ring_nf) r^2*cosh y*(sin_sq_add_cos_sq φ)
theorem shell {r:ℝ}(hr:0<r)(y φ:ℝ):(jac r y φ).det/(2*(k r y φ) 0)=r/2:=by
  rw [jacobian];simp [k];field_simp [hr.ne',(cosh_pos y).ne']
def coupling(g N:ℝ):=g^2*N/(4*π^2)
theorem normalized_weight(g N r:ℝ)(hr:r≠0):
    g^2*N*(4/r^2)*(r/2)/(2*π)^3*(2*π)=2*coupling g N/r:=by
  unfold coupling;field_simp [hr,pi_ne_zero];ring
theorem veto(g N B:ℝ):
    (∫l in (0:ℝ)..B,4*coupling g N*l)=2*coupling g N*B^2:=by
  rw [intervalIntegral.integral_const_mul];norm_num [integral_id];ring
#print axioms nulls
#print axioms transverse
#print axioms jacobian
#print axioms veto
end AdS5CFT4.SUSY.RecoilEikonal
