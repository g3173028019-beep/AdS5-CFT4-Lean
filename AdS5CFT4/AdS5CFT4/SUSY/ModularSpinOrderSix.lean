import AdS5CFT4.SUSY.ModularSpinObstruction

/-! The other elliptic stabilizer of the modular upper half-plane:
ST fixes ρ=−1/2+i√3/2. Its literal integral bosonic matrix has
(ST)^3=−I and (ST)^6=I; either IIB half-compensator obeys
u^6=−1, u^12=1. This independent stabilizer check does not select
a globally consistent branch or claim quantum duality. -/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.IIBSpin
open ModularGroup

def rho:ℍ:=⟨(-1/2:ℂ)+(Real.sqrt 3:ℂ)/2*Complex.I,by
 have H:0<Real.sqrt 3:=Real.sqrt_pos.2 (by norm_num)
 simp [Complex.mul_im,Complex.add_im]
 ⟩
def ST:SL(2,ℤ):=S*T

theorem ST_read(i j:Fin 2):ST i j=(!![0,-1;1,1]:Matrix (Fin 2) (Fin 2) ℤ) i j:=by
 fin_cases i <;>fin_cases j <;> rfl

lemma rho_poly:((rho:ℂ)^2)+(rho:ℂ)+1=0:=by
 change ((-1/2:ℂ)+(Real.sqrt 3:ℂ)/2*Complex.I)^2+
    ((-1/2:ℂ)+(Real.sqrt 3:ℂ)/2*Complex.I)+1=0
 have H:((Real.sqrt 3:ℝ):ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
 linear_combination (Complex.I^2/4)*H+(3/4:ℂ)*Complex.I_sq

theorem ST_fixed:ST • rho=rho:=by
 apply UpperHalfPlane.ext
 rw [coe_specialLinearGroup_apply]
 simp [ST_read]
 have H:(rho:ℂ)+1≠0:=by
  intro E
  have J:=congrArg Complex.im E
  simp at J
  exact rho.im_pos.ne' J
 field_simp [H]
 linear_combination -rho_poly

theorem ST_cube:ST^3= -1:=by
 ext i j
 fin_cases i <;>fin_cases j <;> decide

theorem ST_sixth:ST^6=1:=by
 rw [show ST^6=ST^3*ST^3 by noncomm_ring,ST_cube]
 simp

lemma denom_ST_rho:denom ST rho=(rho:ℂ)+1:=by
 rw [ModularGroup.denom_apply]
 simp [ST_read]
lemma denom_ST_norm:‖denom ST rho‖=1:=by
 rw [denom_ST_rho]
 have H:‖(rho:ℂ)+1‖^2=1:=by
  rw [←Complex.normSq_eq_norm_sq]
  change Complex.normSq ((-1/2:ℂ)+(Real.sqrt 3:ℂ)/2*Complex.I+1)=1
  simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
 nlinarith [norm_nonneg ((rho:ℂ)+1)]
lemma denom_ST_cube:((rho:ℂ)+1)^3= -1:=by linear_combination ((rho:ℂ)+2)*rho_poly

theorem ST_lift_sixth{u:ℂ}(h:IsSpinLift ST rho u):u^6= -1:=by
 unfold IsSpinLift modularSpinSq unitPhase at h
 rw [denom_ST_norm,Complex.ofReal_one,div_one,denom_ST_rho] at h
 rw [show u^6=(u^2)^3 by ring,h,inv_pow,denom_ST_cube,inv_neg,inv_one]

theorem ST_lift_order_twelve{u:ℂ}(h:IsSpinLift ST rho u):u^12=1∧u^6≠1:=by
 constructor
 · rw [show u^12=(u^6)^2 by ring,ST_lift_sixth h];norm_num
 · rw [ST_lift_sixth h];norm_num

#print axioms ST_fixed
#print axioms ST_cube
#print axioms ST_lift_sixth
end AdS5CFT4.SUSY.IIBSpin
