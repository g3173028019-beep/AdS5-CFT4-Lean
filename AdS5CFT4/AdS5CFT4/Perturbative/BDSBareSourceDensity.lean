import AdS5CFT4.Perturbative.BDSBareResolvent
import AdS5CFT4.Perturbative.BDSPositiveAngleDensity

/-! Physical bare BDS differentiated driving term. Taking the actual
imaginary part of the upper shifted exterior resolvent gives the
angle-averaged positive Cauchy kernel, with full normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BDSBare
open Real Complex MeasureTheory Set
open scoped Interval

def cauchyOne(u:ℝ):ℝ:=1/(2*π*(u^2+1/4))
def bareSource(g u:ℝ):ℝ:=average g cauchyOne u

theorem source_im(u:ℝ):((u:ℂ)+I/2)⁻¹.im= - (π*cauchyOne u):=by
  have D:(u^2+1/4:ℝ)≠0:=by positivity
  have E:(u:ℂ)+I/2≠0:=by intro H;have T:=congrArg Complex.im H;simp at T
  have F:((u:ℂ)+I/2)⁻¹=((u:ℂ)-I/2)/((u^2+1/4:ℝ):ℂ):=by
    apply (inv_eq_one_div _).trans
    apply (div_eq_div_iff E (Complex.ofReal_ne_zero.mpr D)).mpr
    push_cast
    linear_combination Complex.I_sq/4
  rw [F,Complex.div_ofReal_im]
  simp [Complex.sub_im,cauchyOne]
  field_simp [pi_ne_zero,D]
  <;>ring

theorem upper_shift_nonzero(g u θ:ℝ):((u:ℂ)+I/2-2*(g:ℂ)*(Real.cos θ:ℂ))≠0:=by
  intro E;have H:=congrArg Complex.im E
  simp [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re] at H

theorem source_density_exact {g u:ℝ}{x:ℂ}(G:g≠0)(X:1<‖x‖)
    (E:(u:ℂ)+I/2=(g:ℂ)*(x+x⁻¹)):
    bareSource g u= -(((g:ℂ)*(x-x⁻¹))⁻¹).im/π:=by
  have T:=actual_resolvent_mean (Complex.ofReal_ne_zero.mpr G) X E
  have C:Continuous (fun θ:ℝ=>(((u:ℂ)+I/2-2*(g:ℂ)*(Real.cos θ:ℂ)))⁻¹):=
    (by fun_prop:Continuous (fun θ:ℝ=>(u:ℂ)+I/2-2*(g:ℂ)*(Real.cos θ:ℂ))).inv₀ (upper_shift_nonzero g u)
  have A:Integrable (fun θ=>(((u:ℂ)+I/2-2*(g:ℂ)*(Real.cos θ:ℂ)))⁻¹) circleMeasure:=
    (C.intervalIntegrable _ _).1
  have H:=congrArg Complex.im T
  unfold circleMean at H
  rw [show 2*(π:ℂ)=((2*π:ℝ):ℂ) by push_cast;ring,←Complex.ofReal_inv] at H
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at H
  have J:=integral_im A
  change (∫θ,((u:ℂ)+I/2-2*(g:ℂ)*(Real.cos θ:ℂ))⁻¹.im ∂circleMeasure)=
    (∫θ,((u:ℂ)+I/2-2*(g:ℂ)*(Real.cos θ:ℂ))⁻¹ ∂circleMeasure).im at J
  rw [←J] at H
  have F:(fun θ:ℝ=>(((u:ℂ)+I/2-2*(g:ℂ)*(Real.cos θ:ℂ))⁻¹).im)=
    fun θ=>-(π*cauchyOne (u-shift g θ)):=by
    funext θ
    rw [show (u:ℂ)+I/2-2*(g:ℂ)*(Real.cos θ:ℂ)=((u-shift g θ:ℝ):ℂ)+I/2 by unfold shift;push_cast;ring,
      source_im]
  rw [F,integral_neg,integral_const_mul] at H
  unfold bareSource average
  rw [←H]
  field_simp [pi_ne_zero]

#print axioms source_density_exact
end AdS5CFT4.Perturbative.BDSBare
