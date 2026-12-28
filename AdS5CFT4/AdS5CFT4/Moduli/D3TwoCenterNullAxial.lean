import AdS5CFT4.Moduli.D3TwoCenterNullMechanics
/-! Actual response normal to the reflection-symmetric circular
plane. A positive axial harmonic-warp Hessian produces a negative
potential Hessian at fixed azimuthal angular momentum. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter.NullOrbit
open Real

def Hz(a C z s:ℝ):ℝ:=
    -4*C*(z+a)/((z+a)^2+s^2)^3-4*C*(z-a)/((z-a)^2+s^2)^3

def Hzz(a C z s:ℝ):ℝ:=
    -4*C/((z+a)^2+s^2)^3+24*C*(z+a)^2/((z+a)^2+s^2)^4
    -4*C/((z-a)^2+s^2)^3+24*C*(z-a)^2/((z-a)^2+s^2)^4

theorem actual_Hz(a C z:ℝ){s:ℝ}(sp:0<s):
    HasDerivAt (fun z=>H a C z s) (Hz a C z s) z:=by
  have A:=(((hasDerivAt_id' z).add_const a).pow 2).add_const (s^2)
  have B:=(((hasDerivAt_id' z).sub_const a).pow 2).add_const (s^2)
  have A0:0<(z+a)^2+s^2:=by positivity
  have B0:0<(z-a)^2+s^2:=by positivity
  unfold H Hz
  apply ((((hasDerivAt_const z C).div (A.pow 2) (pow_ne_zero _ A0.ne')).const_add 1).add
    ((hasDerivAt_const z C).div (B.pow 2) (pow_ne_zero _ B0.ne'))).congr_deriv
  simp only [Pi.pow_apply,Pi.div_apply,Pi.mul_apply,Pi.neg_apply]
  field_simp [A0.ne',B0.ne']
  <;>ring

theorem actual_Hzz(a C z:ℝ){s:ℝ}(sp:0<s):
    HasDerivAt (fun z=>Hz a C z s) (Hzz a C z s) z:=by
  have A:=(((hasDerivAt_id' z).add_const a).pow 2).add_const (s^2)
  have B:=(((hasDerivAt_id' z).sub_const a).pow 2).add_const (s^2)
  have A0:0<(z+a)^2+s^2:=by positivity
  have B0:0<(z-a)^2+s^2:=by positivity
  unfold Hz Hzz
  apply (((((hasDerivAt_id' z).add_const a).const_mul (-4*C)).div (A.pow 3) (pow_ne_zero _ A0.ne')).sub
    ((((hasDerivAt_id' z).sub_const a).const_mul (4*C)).div (B.pow 3) (pow_ne_zero _ B0.ne'))).congr_deriv
  simp only [Pi.pow_apply,Pi.div_apply,Pi.mul_apply,Pi.neg_apply]
  field_simp [A0.ne',B0.ne']
  <;>ring

theorem axial_mid_zero(a C s:ℝ):Hz a C 0 s=0:=by unfold Hz;simp
theorem axial_mid_hess(a C:ℝ){s:ℝ}(sp:0<s):
    Hzz a C 0 s=8*C*(5*a^2-s^2)/(a^2+s^2)^4:=by
  unfold Hzz
  simp only [zero_add,zero_sub,neg_sq]
  field_simp [show a^2+s^2≠0 by positivity]
  ring

def Vz(a C z s:ℝ):ℝ:=-Hz a C z s*s^2/(inversePotential a C z s)^2

theorem actual_Vz(a z:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):
    HasDerivAt (fun z=>potential a C z s) (Vz a C z s) z:=by
  unfold potential Vz
  apply (((actual_Hz a C z sp).mul_const (s^2)).inv (potential_pos a z cp sp).ne').congr_deriv
  unfold inversePotential
  ring

theorem midplane_Vz_zero(a:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):
    HasDerivAt (fun z=>potential a C z s) 0 0:=by
  have J:=actual_Vz a 0 cp sp
  simpa [Vz,axial_mid_zero] using J

theorem actual_midplane_Vzz(a:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):
    HasDerivAt (fun z=>Vz a C z s)
      (-8*C*(5*a^2-s^2)*s^2/((a^2+s^2)^4*(inversePotential a C 0 s)^2)) 0:=by
  have I:HasDerivAt (fun z=>inversePotential a C z s) 0 0:=by
    simpa [inversePotential,axial_mid_zero] using (actual_Hz a C 0 sp).mul_const (s^2)
  unfold Vz
  apply (((actual_Hzz a C 0 sp).neg.mul_const (s^2)).div (I.pow 2)
    (pow_ne_zero _ (potential_pos a 0 cp sp).ne')).congr_deriv
  simp only [Pi.pow_apply,Pi.neg_apply]
  rw [axial_mid_hess a C sp,axial_mid_zero]
  field_simp [(potential_pos a 0 cp sp).ne',show a^2+s^2≠0 by positivity]
  <;>ring

theorem axial_instability_hessian(a:ℝ){C s:ℝ}(cp:0<C)(sp:0<s)(cond:s^2<5*a^2):
    deriv (fun z=>deriv (fun z=>potential a C z s) z) 0<0:=by
  have E:deriv (fun z=>potential a C z s)=fun z=>Vz a C z s:=
    funext fun z=>(actual_Vz a z cp sp).deriv
  rw [E,(actual_midplane_Vzz a cp sp).deriv]
  exact div_neg_of_neg_of_pos (by
    have P:0<8*C*(5*a^2-s^2)*s^2:=by positivity [sub_pos.mpr cond]
    linarith) (by positivity [potential_pos a 0 cp sp])

#print axioms actual_Hz
#print axioms actual_Hzz
#print axioms actual_midplane_Vzz
#print axioms axial_instability_hessian
end AdS5CFT4.Moduli.TwoCenter.NullOrbit
