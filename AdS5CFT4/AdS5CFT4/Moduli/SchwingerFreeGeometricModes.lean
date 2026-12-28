import AdS5CFT4.Moduli.SchwingerFreeFermiGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh
/-! The selected translation and radial-scale variations of the
actual hemisphere produce precisely the sinh(u) and cosh(u)
normal profiles, not artificial test functions. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerFree
open Real

def normalArg(rho s z:ℝ):ℝ:=(s+z^2-rho^2)/(2*rho*z)
def normalRead(rho s z:ℝ):ℝ:=arsinh (normalArg rho s z)

theorem actual_normal_coordinate {rho:ℝ}(rp:0<rho)(e u:ℝ):
    normalArg rho ((r rho e u)^2) (z rho e u)=sinh e:=by
  unfold normalArg r z
  field_simp [rp.ne',(positive_D e u).ne']
  unfold B D
  linear_combination -cosh e^2*cosh_sq_sub_sinh_sq u-cosh_sq_sub_sinh_sq e

theorem actual_inverse_eta {rho:ℝ}(rp:0<rho)(e u:ℝ):
    normalRead rho ((r rho e u)^2) (z rho e u)=e:=by
  rw [normalRead,actual_normal_coordinate rp,arsinh_sinh]

lemma hemisphere_zero(rho u:ℝ):
    r rho 0 u=rho*sinh u/cosh u ∧ z rho 0 u=rho/cosh u:=by
  simp [r,z,D,B]

lemma hemisphere_radius(rho u:ℝ):
    (r rho 0 u)^2+(z rho 0 u)^2=rho^2:=by
  rw [(hemisphere_zero rho u).1,(hemisphere_zero rho u).2]
  field_simp [(cosh_pos u).ne']
  linear_combination -rho^2*cosh_sq_sub_sinh_sq u

def translationArgument(rho u θ d:ℝ):ℝ:=
  normalArg rho ((r rho 0 u*cos θ+d)^2+(r rho 0 u*sin θ)^2) (z rho 0 u)

theorem translation_arg_zero {rho:ℝ}(rp:0<rho)(u θ:ℝ):
    translationArgument rho u θ 0=0:=by
  unfold translationArgument normalArg
  rw [add_zero,show (r rho 0 u*cos θ)^2+(r rho 0 u*sin θ)^2=(r rho 0 u)^2 by
      linear_combination (r rho 0 u)^2*cos_sq_add_sin_sq θ,
    hemisphere_radius,sub_self,zero_div]

theorem translation_arg_jet {rho:ℝ}(rp:0<rho)(u θ:ℝ):
    HasDerivAt (translationArgument rho u θ) (sinh u*cos θ/rho) 0:=by
  have A:=(((hasDerivAt_id' (0:ℝ)).const_add (r rho 0 u*cos θ)).pow 2).add_const
    ((r rho 0 u*sin θ)^2)
  have B:=((A.add_const ((z rho 0 u)^2)).sub_const (rho^2)).div_const (2*rho*z rho 0 u)
  apply B.congr_deriv
  simp only [zero_add,one_mul,OfNat.ofNat_ne_zero,not_false_eq_true,Nat.reduceSub,pow_one]
  rw [(hemisphere_zero rho u).1,(hemisphere_zero rho u).2]
  field_simp [rp.ne',(cosh_pos u).ne'] <;>ring

theorem actual_translation_normal {rho:ℝ}(rp:0<rho)(u θ:ℝ):
    HasDerivAt (fun d=>arsinh (translationArgument rho u θ d)) (sinh u*cos θ/rho) 0:=by
  have A:=(hasDerivAt_arsinh (translationArgument rho u θ 0)).comp 0 (translation_arg_jet rp u θ)
  simpa [Function.comp_def,translation_arg_zero rp,sqrt_one] using A

#print axioms actual_inverse_eta
#print axioms actual_translation_normal
end AdS5CFT4.Moduli.SchwingerFree
