import AdS5CFT4.Protected.SplitHarmonicRadialGreen

/-! Independent near-boundary coefficient of the actual
source-normalized radial H⁵ Green function. At a=Δ−2 it
is (Δ−1)/(2π²), precisely the normalization used in the
selected harmonic split product, not fitted to its amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Filter Set
open scoped Topology
lemma sinh_scaled(u:ℝ):
    Real.sinh u=Real.exp u*(1-Real.exp (-2*u))/2:=by
  rw [Real.sinh_eq,show Real.exp (-u)=Real.exp u*Real.exp (-2*u) by rw [←Real.exp_add];congr 1;ring]
  ring
lemma cosh_scaled(u:ℝ):
    Real.cosh u=Real.exp u*(1+Real.exp (-2*u))/2:=by
  rw [Real.cosh_eq,show Real.exp (-u)=Real.exp u*Real.exp (-2*u) by rw [←Real.exp_add];congr 1;ring]
  ring
theorem exact_boundary_scale(a:ℂ)(u:ℝ)(hu:0<u):
    Complex.exp ((a+2)*(u:ℂ))*radialGreen a u=
      ((a+1)+(1-a)*(Real.exp (-2*u):ℂ))/(2*(π:ℂ)^2*(1-(Real.exp (-2*u):ℂ))^3):=by
  have H:Complex.exp ((a+2)*(u:ℂ))*Complex.exp (-a*(u:ℂ))=(Real.exp u:ℂ)^2:=by
    rw [←Complex.exp_add,show (a+2)*(u:ℂ)+(-a*(u:ℂ))=(u:ℂ)+(u:ℂ) by ring,
      Complex.exp_add,←Complex.ofReal_exp,pow_two]
  have E:(Real.exp u:ℂ)≠0:=by exact_mod_cast (Real.exp_pos u).ne'
  have D:0<1-Real.exp (-2*u):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have Z:(1-(Real.exp (-2*u):ℂ))≠0:=by exact_mod_cast D.ne'
  have P:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  unfold radialGreen
  rw [←mul_div_assoc,←mul_assoc,H,sinh_scaled,cosh_scaled]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]
  field_simp [E,Z,P]
  ring
theorem actual_green_boundary_coefficient(a:ℂ):
    Tendsto (fun u:ℝ=>Complex.exp ((a+2)*(u:ℂ))*radialGreen a u) atTop
      (𝓝 ((a+1)/(2*(π:ℂ)^2))) :=by
  have S:Tendsto (fun u:ℝ=>-2*u) atTop atBot:=by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_ge_atTop (-b/2)] with u hu
    linarith
  have H:=Real.tendsto_exp_atBot.comp S
  have C:=Complex.continuous_ofReal.continuousAt.tendsto.comp H
  have D:ContinuousAt (fun v:ℂ=>((a+1)+(1-a)*v)/(2*(π:ℂ)^2*(1-v)^3)) 0:=by
    apply (continuousAt_const.add (continuousAt_id.const_mul (1-a))).div
      (((continuousAt_const.sub continuousAt_id).pow 3).const_mul (2*(π:ℂ)^2))
    simp
  have J:=D.tendsto.comp C
  change Tendsto (fun u:ℝ=>((a+1)+(1-a)*(Real.exp (-2*u):ℂ))/(2*(π:ℂ)^2*(1-(Real.exp (-2*u):ℂ))^3)) atTop
    (𝓝 ((a+1+(1-a)*(0:ℂ))/(2*(π:ℂ)^2*(1-0)^3))) at J
  simp only [mul_zero,add_zero,sub_zero,one_pow,mul_one] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  exact (exact_boundary_scale a u hu).symm
#print axioms exact_boundary_scale
#print axioms actual_green_boundary_coefficient
end AdS5CFT4.Protected.SplitH
