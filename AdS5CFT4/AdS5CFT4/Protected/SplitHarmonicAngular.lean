import AdS5CFT4.Protected.SplitHarmonicStereo

/-! Collinear boundary convolution in principal series equals
the actual compact angular integral of the hyperbolic zonal
profile. The common radius-one point supplies the independently
fixed π²/6 normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Set MeasureTheory

def angular(ν u t:ℝ):ℂ:=Complex.exp (-plus ν*(Real.log (D u t):ℂ))
def zonal(ν u:ℝ):ℂ:=(3/4:ℂ)*∫t:ℝ in Ioo (-1) 1,((1-t^2:ℝ):ℂ)*angular ν u t
lemma kernel_factor(ν u r:ℝ):
    splitRad ν (Real.exp u) r=splitRad ν 1 r*angular ν u (stereo r):=by
  have Z:0<Real.exp u:=Real.exp_pos _
  have H:0<D u (stereo r):=by rw [D_stereo];positivity
  have R:Real.exp u/((Real.exp u)^2+r^2)=(1/(1+r^2))/D u (stereo r):=by
    rw [D_stereo]
    field_simp [Z.ne',show 0<1+r^2 by positivity,show 0<(Real.exp u)^2+r^2 by positivity]
  unfold splitRad rawKernel angular
  norm_num
  rw [R,Real.log_div (by positivity) H.ne',Complex.ofReal_sub]
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  rw [Real.log_div zero_lt_one.ne' (by positivity:1+r^2≠0),Real.log_one]
  push_cast;ring
lemma radial_density(ν u r:ℝ)(hr:0<r):
    (r^3:ℝ)*splitRad ν (Real.exp u) r=
      (((1/16:ℝ)*|-4*r/(1+r^2)^2| *(1-(stereo r)^2):ℝ):ℂ)*angular ν u (stereo r):=by
  rw [kernel_factor,coincidence_rad]
  have H:(r^3:ℝ)*(1+r^2)^(-4:ℝ)=(1/16:ℝ)*|-4*r/(1+r^2)^2| *(1-(stereo r)^2):=by
    rw [Real.rpow_neg (by positivity),show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,←div_eq_mul_inv]
    exact stereo_jac r hr
  rw [←mul_assoc,←Complex.ofReal_mul,H]
theorem angular_conv(ν u:ℝ):
    splitBoundary ν (Real.exp u)=(π:ℂ)^2/6*zonal ν u:=by
  rw [actual_radial_conv]
  let f:ℝ→ℂ:=fun t=>((1-t^2:ℝ):ℂ)*angular ν u t
  have J:=integral_image_eq_integral_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=stereo)
    measurableSet_Ioi (fun r _=>(stereo_jet r).hasDerivWithinAt) stereo_inj f
  rw [stereo_image] at J
  have E:(∫r:ℝ in Ioi 0,(r^3:ℝ)*splitRad ν (Real.exp u) r)=
      (1/16:ℂ)*∫t:ℝ in Ioo (-1) 1,f t:=by
    rw [J,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change (r^3:ℝ)*splitRad ν (Real.exp u) r=(1/16:ℂ)*((|-4*r/(1+r^2)^2|:ℝ) • f (stereo r))
    rw [radial_density ν u r hr]
    unfold f
    simp only [Complex.real_smul]
    push_cast;ring
  rw [E,zonal]
  unfold f
  ring
theorem zonal_at_zero(ν:ℝ):zonal ν 0=1:=by
  have H:=coincidence_mass ν
  rw [←Real.exp_zero,angular_conv] at H
  have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  apply (mul_right_cancel₀ (show (π:ℂ)^2/6≠0 by positivity))
  rw [mul_comm,H,one_mul]
#print axioms kernel_factor
#print axioms angular_conv
#print axioms zonal_at_zero
end AdS5CFT4.Protected.SplitH
