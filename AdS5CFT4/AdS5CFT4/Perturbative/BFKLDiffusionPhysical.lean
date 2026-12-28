import AdS5CFT4.Perturbative.BFKLDiffusionFull

/-! Actual n=0 forward LL diffusion with general integrable
impact smearing. The original linearized SYM BFKL normalization
is αbar=λ/(4π²). A source spectral evolution is supplied by
the forward LL Green-function formula (e.g. hep-ph/9901397,
Eq11 at gap parameter Δ=0; angular projection and external radial prefactor stripped). The exact characteristic was independently derived
from the actual dipole integral. This is the selected
massless and fixed-coupling approximation, not all-channel
or NLO physical scattering. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter MeasureTheory Set
open scoped Topology

theorem real_gaussian_cos {d:ℝ}(D:0<d)(b:ℝ):
    (∫x:ℝ,exp (-d*x^2)*cos (b*x))=sqrt (π/d)*exp (-b^2/(4*d)):=by
  let G:ℝ→ℂ:=fun x=>Complex.exp (Complex.I*(b:ℂ)*(x:ℂ))*Complex.exp (-(d:ℂ)*(x:ℂ)^2)
  have B:0<(d:ℂ).re:=by simpa using D
  have I:Integrable G:=by
    unfold G
    simp_rw [←Complex.exp_add,show ∀x:ℝ,Complex.I*(b:ℂ)*(x:ℂ)+ -(d:ℂ)*(x:ℂ)^2=
      -(d:ℂ)*(x:ℂ)^2+(Complex.I*(b:ℂ))*(x:ℂ)+0 by intro;ring]
    exact integrable_cexp_quadratic B _ _
  have J:(∫x:ℝ,G x)=(sqrt (π/d)*exp (-b^2/(4*d)):ℝ):=by
    unfold G
    rw [fourierIntegral_gaussian B (b:ℂ)]
    have E:((sqrt (π/d):ℝ):ℂ)=((π:ℂ)/(d:ℂ))^(1/2:ℂ):=by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
      push_cast
      norm_num
    rw [←E]
    push_cast
    rfl
  have E:(fun x:ℝ=>exp (-d*x^2)*cos (b*x))=(fun x=>RCLike.re (G x)):=by
    funext x
    unfold G
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,Complex.I_re,Complex.I_im,pow_two]
    ring
  rw [E,integral_re I,J]
  rfl

def normalizedForward(A:ℝ→ℝ)(R b:ℝ):ℝ:=
  R*(∫ν:ℝ,modeDensity A R b ν)/(2*π)

theorem physical_diffusion_scaled {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)
    (H:ContinuousAt A 0){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C)(b:ℝ):
    Tendsto (fun R:ℝ=>normalizedForward A R b) atTop
      (𝓝 (A 0*exp (-b^2/(4*diffusionConstant))/(2*sqrt (π*diffusionConstant)))):=by
  have J:=(full_diffusion_integral M I H C0 B b).div_const (2*π)
  have E:(∫x:ℝ,A 0*exp (-diffusionConstant*x^2)*cos (b*x))=
      A 0*(sqrt (π/diffusionConstant)*exp (-b^2/(4*diffusionConstant))):=by
    have E:(fun x:ℝ=>A 0*exp (-diffusionConstant*x^2)*cos (b*x))=
      fun x=>A 0*(exp (-diffusionConstant*x^2)*cos (b*x)):=by funext x;ring
    rw [E,integral_const_mul,real_gaussian_cos diff_constant_pos]
  rw [E] at J
  have G: sqrt (π/diffusionConstant)*sqrt (π*diffusionConstant)=π:=by
    rw [←sqrt_mul (div_nonneg pi_pos.le diff_constant_pos.le),show (π/diffusionConstant)*(π*diffusionConstant)=π^2 by field_simp [diff_constant_pos.ne'] <;>ring,Real.sqrt_sq pi_pos.le]
  have P:0<π*diffusionConstant:=mul_pos pi_pos diff_constant_pos
  have X:A 0*(sqrt (π/diffusionConstant)*exp (-b^2/(4*diffusionConstant)))/(2*π)=
      A 0*exp (-b^2/(4*diffusionConstant))/(2*sqrt (π*diffusionConstant)):=by
    field_simp [pi_ne_zero,(sqrt_pos.mpr P).ne']
    linear_combination (A 0)*G
  rw [X] at J
  exact J

def physicalForward(A:ℝ→ℝ)(a Y ℓ:ℝ):ℝ:=
  (∫ν:ℝ,A ν*exp (a*Y*coeff (2*ν))*cos (ℓ*ν))/(2*π)

theorem physical_scaling_eq(A:ℝ→ℝ){a Y:ℝ}(P:0<a*Y)(b:ℝ):
    sqrt (a*Y)*exp (-(a*Y)*(4*log 2))*physicalForward A a Y (b*sqrt (a*Y))=
      normalizedForward A (sqrt (a*Y)) b:=by
  unfold physicalForward normalizedForward
  rw [show sqrt (a*Y)*exp (-(a*Y)*(4*log 2))*((∫ν:ℝ,A ν*exp (a*Y*coeff (2*ν))*cos (b*sqrt (a*Y)*ν))/(2*π))=
      sqrt (a*Y)*((exp (-(a*Y)*(4*log 2))*(∫ν:ℝ,A ν*exp (a*Y*coeff (2*ν))*cos (b*sqrt (a*Y)*ν)))/(2*π)) by ring,
    ←integral_const_mul]
  have K:(∫ν:ℝ,exp (-(a*Y)*(4*log 2))*(A ν*exp (a*Y*coeff (2*ν))*cos (b*sqrt (a*Y)*ν)))=
      ∫ν:ℝ,modeDensity A (sqrt (a*Y)) b ν:=by
    apply integral_congr_ae
    apply ae_of_all
    intro ν
    change exp (-(a*Y)*(4*log 2))*(A ν*exp (a*Y*coeff (2*ν))*cos (b*sqrt (a*Y)*ν))=modeDensity A (sqrt (a*Y)) b ν
    unfold modeDensity spectralDeficit
    rw [sq_sqrt P.le,show exp (-(a*Y)*(4*log 2))*(A ν*exp (a*Y*coeff (2*ν))*cos (b*sqrt (a*Y)*ν))=
      A ν*(exp (-(a*Y)*(4*log 2))*exp (a*Y*coeff (2*ν)))*cos (b*sqrt (a*Y)*ν) by ring,←exp_add]
    congr 2
    ring
  rw [K]
  ring

theorem physical_large_rapidity {A:ℝ→ℝ}(M:Measurable A)(I:Integrable A)
    (H:ContinuousAt A 0){C:ℝ}(C0:0≤C)(B:∀ν,|A ν|≤C){a:ℝ}(P:0<a)(b:ℝ):
    Tendsto (fun Y:ℝ=>sqrt (a*Y)*exp (-(a*Y)*(4*log 2))*physicalForward A a Y (b*sqrt (a*Y))) atTop
      (𝓝 (A 0*exp (-b^2/(4*diffusionConstant))/(2*sqrt (π*diffusionConstant)))):=by
  have T:Tendsto (fun Y:ℝ=>sqrt (a*Y)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp ((tendsto_const_mul_atTop_of_pos P).mpr tendsto_id)
  have J:=(physical_diffusion_scaled M I H C0 B b).comp T
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Y Y0
  exact (physical_scaling_eq A (mul_pos P Y0) b).symm

#print axioms real_gaussian_cos
#print axioms physical_large_rapidity
end AdS5CFT4.Perturbative.Regge
