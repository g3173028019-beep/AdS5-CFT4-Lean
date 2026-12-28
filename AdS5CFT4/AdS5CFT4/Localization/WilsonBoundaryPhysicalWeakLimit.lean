import AdS5CFT4.Localization.WilsonBoundaryPhysicalWeakFold
/-! Actual measured first physical weak coefficient, with a
uniform integrable bound in the moving large-root chart. -/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z zinv w z_ne zinv_inv z_cont int_char char_pow_nat zprod circle_int)
open CuspLaurent (char)
open SchurGas (circle circle_mass)
local notation "posZero" => 𝓝[>] (0:ℝ)

def weakDensityLimit(s t:ℝ):ℂ:=z t^2/(weakX s)^2*(weakLimit t:ℂ)

lemma weakDensity_meas(g s:ℝ):Measurable (weakDensity g s):=by
  have D:Continuous (weakDen g s):=by
    unfold weakDen
    exact continuous_const.sub (continuous_const.mul (z_cont.pow 2))
  have W:Continuous (fun t:ℝ=>(weakWeight g t:ℂ)):=by
    have H:Continuous (fun t:ℝ=>logReal g t):=by
      unfold logReal
      have J:Continuous (fun t=>2*π*g*(w t).re):=continuous_const.mul (Complex.continuous_re.comp CurvatureContour.w_cont)
      exact (sinhc_cont.comp J).log (fun t=>(BoundaryFlavor.sinhc_pos _).ne')
    exact Complex.continuous_ofReal.comp (H.div_const _)
  unfold weakDensity
  exact (((z_cont.pow 2).measurable.div D.measurable).mul W.measurable)

lemma weakDensity_bound{g s:ℝ}(G:0<g)(A:s∈Ioo 0 (1/4))(H:g≤weakH s/2)(t:ℝ):
    ‖weakDensity g s t‖≤16*π^2/weakH s^2:=by
  have D:0<weakH s^2/2:=by positivity [weakH_pos A]
  have U:=weak_den_bound G A H t
  unfold weakDensity
  rw [norm_mul,norm_div,norm_pow,z_norm,one_pow,Complex.norm_real,Real.norm_eq_abs]
  calc _≤(1/‖weakDen g s t‖)*(8*π^2):=mul_le_mul_of_nonneg_left (weakWeight_bound G t) (by positivity)
       _≤(1/(weakH s^2/2))*(8*π^2):=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) D U) (by positivity)
       _=_:=by ring

lemma weakDensity_point{s:ℝ}(A:s∈Ioo 0 (1/4))(t:ℝ):
    Tendsto (fun g=>weakDensity g s t) posZero (𝓝 (weakDensityLimit s t)):=by
  have D:Tendsto (fun g:ℝ=>g) posZero (𝓝 0):=nhdsWithin_le_nhds
  have G:=Complex.continuous_ofReal.continuousAt.tendsto.comp D
  have J:(0:ℂ)=(↑(0:ℝ):ℂ):=by norm_num
  rw [←J] at G
  have U:=((g_root_limit A).pow 2).sub ((G.pow 2).mul_const (z t^2))
  simp only [zero_pow (by norm_num:2≠0),zero_mul,sub_zero] at U
  have K:Tendsto (fun _:ℝ=>z t^2) posZero (𝓝 (z t^2)):=tendsto_const_nhds
  have V:=(K.div U (pow_ne_zero _ (weakX_ne A))).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (weakWeight_point t))
  exact V

lemma weakMoment_exact:
    (∫t,z t^2*(weakLimit t:ℂ) ∂circle)=(2*π^2/3:ℝ):=by
  have E(t:ℝ):((z t).re:ℂ)=(z t+zinv t)/2:=by
    have H:=w_real t
    rw [w_re_z] at H
    change ((2*(z t).re:ℝ):ℂ)=z t+zinv t at H
    push_cast at H
    rw [←H]
    ring
  have J(t:ℝ):z t^2*(weakLimit t:ℂ)=(2*π^2/3:ℂ)*(z t^4+2*z t^2+1):=by
    unfold weakLimit
    push_cast
    rw [E,zinv_inv]
    field_simp [z_ne t]
    ring
  have A(n:ℕ)(H:0<n):(∫t,z t^n ∂circle)=0:=by
    unfold z
    simp_rw [char_pow_nat,show ∀(n:ℕ), (n:ℤ)*(1:ℤ)=n by simp]
    rw [int_char]
    simp [H.ne']
  have B(n:ℕ):Integrable (fun t=>z t^n) circle:=circle_int _ (z_cont.pow _)
  have C:Integrable (fun t=>z t^4+2*z t^2) circle:=(B 4).add ((B 2).const_mul _)
  have D:Integrable (fun _:ℝ=>(1:ℂ)) circle:=integrable_const _
  simp_rw [J]
  rw [integral_const_mul,integral_add C D,integral_add (B 4) ((B 2).const_mul _),integral_const_mul,A 4 (by norm_num),A 2 (by norm_num)]
  simp [integral_const,measureReal_def,circle_mass]
  
theorem actual_weak_complex{s:ℝ}(A:s∈Ioo 0 (1/4)):
    Tendsto (fun g=>P g (pPlus g s)/(g:ℂ)^4) posZero
      (𝓝 (((2*π^2/3:ℝ):ℂ)/(weakX s)^2)):=by
  have H:Tendsto (fun g=>∫t,weakDensity g s t ∂circle) posZero (𝓝 (∫t,weakDensityLimit s t ∂circle)):=by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _:ℝ=>16*π^2/weakH s^2)
    · exact Eventually.of_forall (fun g=>(weakDensity_meas g s).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<weakH s/2 by positivity [weakH_pos A]))] with g G U
      exact Eventually.of_forall (fun t=>weakDensity_bound G A (le_of_lt U) t)
    · exact integrable_const _
    · exact Eventually.of_forall (fun t=>weakDensity_point A t)
  have E:(∫t,weakDensityLimit s t ∂circle)=((2*π^2/3:ℝ):ℂ)/(weakX s)^2:=by
    have J(t:ℝ):weakDensityLimit s t=(z t^2*(weakLimit t:ℂ))/(weakX s)^2:=by unfold weakDensityLimit;ring
    simp_rw [J]
    rw [integral_div,weakMoment_exact]
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  exact (weak_binding G A).symm

theorem actual_weak_phase{s:ℝ}(A:s∈Ioo 0 (1/4)):
    Tendsto (fun g=>pPhase g s/g^4) posZero
      (𝓝 (-(16*π^2/3)*Real.sin (angle s)^2*Real.sin (2*angle s))):=by
  have H:=((Complex.continuous_im.continuousAt.tendsto.comp (actual_weak_complex A)).const_mul 2)
  have R:0<weakH s:=weakH_pos A
  have E:((2*π^2/3:ℝ):ℂ)/(weakX s)^2=
      ((8*π^2/3*Real.sin (angle s)^2:ℝ):ℂ)*(conj (z s))^2:=by
    unfold weakX weakH
    rw [mul_pow,←z_inverse]
    push_cast
    field_simp [(pSin_pos A).ne',z_ne s]
    <;>ring
  rw [E] at H
  have Y:2*(((8*π^2/3*Real.sin (angle s)^2:ℝ):ℂ)*(conj (z s))^2).im=
      -(16*π^2/3)*Real.sin (angle s)^2*Real.sin (2*angle s):=by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    have J:((conj (z s))^2).im= -2*Real.cos (angle s)*Real.sin (angle s):=by
      rw [pow_two,Complex.mul_im,Complex.conj_re,Complex.conj_im,z_re,z_im]
      unfold angle
      ring
    rw [J,Real.sin_two_mul]
    ring
  rw [Y] at H
  apply H.congr'
  exact Eventually.of_forall (fun g=>by
    change 2*(P g (pPlus g s)/(g:ℂ)^4).im=pPhase g s/g^4
    rw [←Complex.ofReal_pow,Complex.div_ofReal_im,pPhase_read]
    ring)

#print axioms weakMoment_exact
#print axioms actual_weak_phase
end AdS5CFT4.Localization.BoundaryDressing
