import AdS5CFT4.Moduli.RGFGPWSuperpotential
import Mathlib.LinearAlgebra.Matrix.Notation
/-! Derive all four coordinate second derivatives of the canonical
superpotential. The potential Hessian at a supersymmetric stationary
point follows by differentiating the actual potential gradients;
no quadratic mass ansatz. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.FGPW
open Real Matrix
def Uxx(L x y:ℝ):ℝ:=(2*R x^2*(cosh y-3)-(cosh y+1)/R x)/(3*L)
def Uxy(L x y:ℝ):ℝ:=2/(L*sqrt 6)*(R x^2+1/R x)*sinh y
def Uyy(L x y:ℝ):ℝ:=(R x^2-2/R x)*cosh y/L
theorem Uxx_jet {L:ℝ}(lp:0<L)(x y:ℝ):
    HasDerivAt (fun t=>Ux L t y) (Uxx L x y) x:=by
  have s:0<sqrt (6:ℝ):=by positivity
  have sq:(sqrt (6:ℝ))^2=6:=by norm_num
  apply (((((R_jet x).pow 2).mul_const (cosh y-3)).add
    ((hasDerivAt_const x (cosh y+1)).div (R_jet x) (Rpos x).ne')).const_mul (2/(L*sqrt 6))).congr_deriv
  unfold Uxx
  field_simp [lp.ne',s.ne',(Rpos x).ne']
  ring_nf;rw [sq];ring
theorem Uxy_jet {L:ℝ}(lp:0<L)(x y:ℝ):
    HasDerivAt (Ux L x) (Uxy L x y) y:=by
  apply (((((hasDerivAt_cosh y).sub_const 3).const_mul (R x^2)).add
    (((hasDerivAt_cosh y).add_const 1).div_const (R x))).const_mul (2/(L*sqrt 6))).congr_deriv
  unfold Uxy;ring
theorem Uyx_jet {L:ℝ}(lp:0<L)(x y:ℝ):
    HasDerivAt (fun t=>Uy L t y) (Uxy L x y) x:=by
  have s:0<sqrt (6:ℝ):=by positivity
  apply (((((R_jet x).pow 2).sub ((hasDerivAt_const x (2:ℝ)).div (R_jet x) (Rpos x).ne')).mul_const (sinh y)).div_const L).congr_deriv
  unfold Uxy;field_simp [lp.ne',s.ne',(Rpos x).ne'] <;>ring
theorem Uyy_jet {L:ℝ}(lp:0<L)(x y:ℝ):
    HasDerivAt (Uy L x) (Uyy L x y) y:=by
  apply (((hasDerivAt_sinh y).const_mul (R x^2-2/R x)).div_const L).congr_deriv
  rfl
def Vx(L x y:ℝ):ℝ:=Ux L x y*Uxx L x y+Uy L x y*Uxy L x y-2/3*(U L x y*Ux L x y)
def Vy(L x y:ℝ):ℝ:=Ux L x y*Uxy L x y+Uy L x y*Uyy L x y-2/3*(U L x y*Uy L x y)
theorem Vx_jet {L:ℝ}(lp:0<L)(x y:ℝ):HasDerivAt (fun t=>V L t y) (Vx L x y) x:=by
  apply (((((Uxx_jet lp x y).pow 2).add ((Uyx_jet lp x y).pow 2)).div_const 2).sub (((actual_Ux lp x y).pow 2).div_const 3)).congr_deriv
  unfold Vx;ring
theorem Vy_jet {L:ℝ}(lp:0<L)(x y:ℝ):HasDerivAt (V L x) (Vy L x y) y:=by
  apply (((((Uxy_jet lp x y).pow 2).add ((Uyy_jet lp x y).pow 2)).div_const 2).sub (((actual_Uy lp x y).pow 2).div_const 3)).congr_deriv
  unfold Vy;ring
def H(L x y:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![Uxx L x y,Uxy L x y;Uxy L x y,Uyy L x y]
def actualMass(L x y:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![deriv (fun t=>deriv (fun s=>V L s y) t) x,
     deriv (fun t=>deriv (fun s=>V L s t) x) y;
     deriv (fun t=>deriv (V L t) y) x,
     deriv (fun t=>deriv (V L x) t) y]
theorem actual_mass_at {L x y:ℝ}(lp:0<L)(xz:Ux L x y=0)(yz:Uy L x y=0):
    actualMass L x y=H L x y*H L x y-(2/3*U L x y)•H L x y:=by
  have xxx:DifferentiableAt ℝ (fun t=>Uxx L t y) x:=by unfold Uxx R;fun_prop (disch:=positivity)
  have xyx:DifferentiableAt ℝ (fun t=>Uxy L t y) x:=by unfold Uxy R;fun_prop (disch:=positivity)
  have yyx:DifferentiableAt ℝ (fun t=>Uyy L t y) x:=by unfold Uyy R;fun_prop (disch:=positivity)
  have xxy:DifferentiableAt ℝ (Uxx L x) y:=by unfold Uxx;fun_prop
  have xyy:DifferentiableAt ℝ (Uxy L x) y:=by unfold Uxy;fun_prop
  have yyy:DifferentiableAt ℝ (Uyy L x) y:=by unfold Uyy;fun_prop
  have e1:deriv (fun t=>Vx L t y) x=Uxx L x y^2+Uxy L x y^2-2/3*U L x y*Uxx L x y:=by
    have d:=(((Uxx_jet lp x y).fun_mul xxx.hasDerivAt).fun_add
      ((Uyx_jet lp x y).fun_mul xyx.hasDerivAt)).fun_sub
      (((actual_Ux lp x y).fun_mul (Uxx_jet lp x y)).const_mul (2/3))
    unfold Vx;rw [d.deriv];simp [xz,yz];ring
  have e2:deriv (Vx L x) y=Uxy L x y*Uxx L x y+Uyy L x y*Uxy L x y-2/3*U L x y*Uxy L x y:=by
    have d:=(((Uxy_jet lp x y).fun_mul xxy.hasDerivAt).fun_add
      ((Uyy_jet lp x y).fun_mul xyy.hasDerivAt)).fun_sub
      (((actual_Uy lp x y).fun_mul (Uxy_jet lp x y)).const_mul (2/3))
    unfold Vx;rw [d.deriv];simp [xz,yz];ring
  have e3:deriv (fun t=>Vy L t y) x=Uxx L x y*Uxy L x y+Uxy L x y*Uyy L x y-2/3*U L x y*Uxy L x y:=by
    have d:=(((Uxx_jet lp x y).fun_mul xyx.hasDerivAt).fun_add
      ((Uyx_jet lp x y).fun_mul yyx.hasDerivAt)).fun_sub
      (((actual_Ux lp x y).fun_mul (Uyx_jet lp x y)).const_mul (2/3))
    unfold Vy;rw [d.deriv];simp [xz,yz];ring
  have e4:deriv (Vy L x) y=Uxy L x y^2+Uyy L x y^2-2/3*U L x y*Uyy L x y:=by
    have d:=(((Uxy_jet lp x y).fun_mul xyy.hasDerivAt).fun_add
      ((Uyy_jet lp x y).fun_mul yyy.hasDerivAt)).fun_sub
      (((actual_Uy lp x y).fun_mul (Uyy_jet lp x y)).const_mul (2/3))
    unfold Vy;rw [d.deriv];simp [xz,yz];ring
  unfold actualMass
  simp_rw [(Vx_jet lp _ _).deriv,(Vy_jet lp _ _).deriv]
  rw [e1,e2,e3,e4]
  ext i j;fin_cases i <;>fin_cases j <;>simp [H,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;>ring
#print axioms Uxx_jet
#print axioms Uyx_jet
#print axioms actual_mass_at
end AdS5CFT4.Moduli.RGWall.FGPW
