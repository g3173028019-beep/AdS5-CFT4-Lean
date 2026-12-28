import AdS5CFT4.Moduli.D3TwoCenterNullAxial
import AdS5CFT4.Moduli.D3TwoCenterNullRadial
/-! Actual constant-radius, constant-axial-position circular null
solutions of the selected geodesic Lagrangian. Verify the original
two coordinate Euler forces, rather than assuming a double zero
of the reduced first integral already solves the equations. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter.NullOrbit
open Real Filter Set
open scoped Topology

def Hs(a C s:ℝ):ℝ:= -8*C*s/(a^2+s^2)^3

theorem actual_Hs(a C:ℝ){s:ℝ}(sp:0<s):
    HasDerivAt (fun s=>H a C 0 s) (Hs a C s) s:=by
  have Y:(fun s=>H a C 0 s)=(fun s=>1+2*C/(a^2+s^2)^2):=by
    funext t;unfold H;simp;ring
  rw [Y]
  have G:=((hasDerivAt_pow 2 s).const_add (a^2)).pow 2
  unfold Hs
  apply (((hasDerivAt_const s (2*C)).div G (show (a^2+s^2)^2≠0 by positivity)).const_add 1).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [show a^2+s^2≠0 by positivity]
  ring

theorem critical_original_Hs {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)
    (crit:Fd (μ a C) (q a s)=0):
    Hs a C s*s^2+2*s*H a C 0 s=0:=by
  have I:=((actual_Hs a C sp).mul (hasDerivAt_pow 2 s))
  have V:HasDerivAt (fun s=>potential a C 0 s)
      (-(Hs a C s*s^2+2*s*H a C 0 s)/(inversePotential a C 0 s)^2) s:=by
    apply (I.inv (potential_pos a 0 cp sp).ne').congr_deriv
    simp only [Pi.mul_apply,inversePotential]
    ring
  have W:=actual_midVd ap cp sp
  rw [show midVd a C s=0 from by unfold midVd;rw [crit];ring] at W
  have E:=V.unique W
  have e:-(Hs a C s*s^2+2*s*H a C 0 s)=0:=
    (div_eq_zero_iff.mp E).resolve_right (pow_ne_zero _ (potential_pos a 0 cp sp).ne')
  linarith

theorem original_axial_force_zero(a dt dφ:ℝ){C s:ℝ}(cp:0<C)(sp:0<s):
    HasDerivAt (fun z=>lag a C z s dt 0 0 dφ) 0 0:=by
  have H0:HasDerivAt (fun z=>H a C z s) 0 0:=by
    simpa [axial_mid_zero] using actual_Hz a C 0 sp
  have D:=H0.sqrt (H_pos a 0 cp sp).ne'
  have J:HasDerivAt (fun z=>sqrt (H a C z s)) 0 0:=D.congr_deriv (by simp)
  unfold lag
  apply (((hasDerivAt_const (0:ℝ) (-dt^2)).div J (sqrt_pos.mpr (H_pos a 0 cp sp)).ne').add
    (J.mul_const (0^2+0^2+s^2*dφ^2))).div_const 2 |>.congr_deriv
  simp

theorem original_radial_force_zero {a C s:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)
    (dt dφ:ℝ)(crit:Fd (μ a C) (q a s)=0)
    (hn:lag a C 0 s dt 0 0 dφ=0):
    HasDerivAt (fun s=>lag a C 0 s dt 0 0 dφ) 0 s:=by
  have hp:=H_pos a 0 cp sp
  have w:=sqrt_pos.mpr hp
  have D:HasDerivAt (fun s=>sqrt (H a C 0 s)) (Hs a C s/(2*sqrt (H a C 0 s))) s:=
    (actual_Hs a C sp).sqrt hp.ne'
  have Q:=((hasDerivAt_pow 2 s).mul_const (dφ^2)).const_add (0^2+0^2)
  have E:=critical_original_Hs ap cp sp crit
  have N:dt^2=H a C 0 s*s^2*dφ^2:=by
    unfold lag at hn
    field_simp [w.ne'] at hn
    rw [sq_sqrt hp.le] at hn
    linarith
  unfold lag
  apply ((((hasDerivAt_const s (-dt^2)).div D w.ne').add (D.mul Q)).div_const 2).congr_deriv
  rw [N]
  field_simp [w.ne']
  rw [sq_sqrt hp.le]
  linear_combination (2*H a C 0 s*dφ^2)*E

def circularE(a C s J:ℝ):ℝ:=sqrt (J^2*potential a C 0 s)

theorem actual_selected_circle {a C s J:ℝ}(ap:0<a)(cp:0<C)(sp:0<s)(Jn:J≠0)
    (crit:Fd (μ a C) (q a s)=0):
    let E:=circularE a C s J
    let T:=td a C 0 s E
    let A:=φd a C 0 s J
    0<E ∧ lag a C 0 s T 0 0 A=0 ∧
      HasDerivAt (fun z=>lag a C z s T 0 0 A) 0 0 ∧
      HasDerivAt (fun r=>lag a C 0 r T 0 0 A) 0 s:=by
  have V:0<potential a C 0 s:=inv_pos.mpr (potential_pos a 0 cp sp)
  have Ep:0<circularE a C s J:=sqrt_pos.mpr (mul_pos (sq_pos_of_ne_zero Jn) V)
  have Es:circularE a C s J^2=J^2*potential a C 0 s:=sq_sqrt (mul_nonneg (sq_nonneg _) V.le)
  have N:=canonical_null_lag a 0 (circularE a C s J) J cp sp
  rw [Es] at N
  have hn:lag a C 0 s (td a C 0 s (circularE a C s J)) 0 0 (φd a C 0 s J)=0:=by rw [N];ring
  exact ⟨Ep,hn,original_axial_force_zero a _ _ cp sp,original_radial_force_zero ap cp sp _ _ crit hn⟩

#print axioms actual_Hs
#print axioms critical_original_Hs
#print axioms original_axial_force_zero
#print axioms original_radial_force_zero
#print axioms actual_selected_circle
end AdS5CFT4.Moduli.TwoCenter.NullOrbit
