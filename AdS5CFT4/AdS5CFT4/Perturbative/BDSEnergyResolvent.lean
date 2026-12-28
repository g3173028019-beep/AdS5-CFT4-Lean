import AdS5CFT4.Perturbative.BDSBareSourceDensity

/-! Bare BDS physical excitation energy. The actual upper exterior
root obeys z=g(x+x⁻¹); the weighted semicircle resolvent equals g/x.
Its imaginary part is the magnon energy E−1=−4g Im(x⁻¹).
This derives a true positive energy kernel without guessing a
Bessel spectral density, and without inserting dressing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BDSBare
open Real Complex MeasureTheory Set
open scoped Interval

def cphase(g θ:ℝ):ℂ:=2*(g:ℂ)*(Real.cos θ:ℂ)
def upper(u:ℝ):ℂ:=(u:ℂ)+I/2
def bareRes(g u θ:ℝ):ℂ:=(upper u-cphase g θ)⁻¹
def weightedRes(g u θ:ℝ):ℂ:=(4*g^2*Real.sin θ^2:ℝ)*bareRes g u θ

theorem bareRes_cont(g u:ℝ):Continuous (bareRes g u):=
  (by unfold upper cphase;fun_prop :Continuous (fun θ=>upper u-cphase g θ)).inv₀
    (fun θ=>upper_shift_nonzero g u θ)

theorem angle_cos_zero(g:ℝ):circleMean (cphase g)=0:=by
  unfold circleMean cphase
  rw [integral_const_mul,←intervalIntegral.integral_of_le (by positivity:0 ≤ 2*π)]
  rw [intervalIntegral.integral_ofReal,integral_cos]
  simp

theorem circleMean_const(c:ℂ):circleMean (fun _:ℝ=>c)=c:=by
  unfold circleMean
  rw [integral_const]
  change (2*(π:ℂ))⁻¹*(((circleMeasure Set.univ).toReal:ℝ) • c)=c
  rw [circle_mass,Complex.real_smul]
  push_cast
  field_simp [pi_ne_zero]

theorem weighted_point(g u θ:ℝ):
    weightedRes g u θ=(4*(g:ℂ)^2-(upper u)^2)*bareRes g u θ+upper u+cphase g θ:=by
  have N:upper u-cphase g θ≠0:=upper_shift_nonzero g u θ
  unfold weightedRes bareRes
  field_simp [N]
  unfold cphase
  push_cast
  linear_combination (4*(g:ℂ)^2)*(Complex.sin_sq_add_cos_sq (θ:ℂ))

theorem weighted_mean(g u:ℝ){x:ℂ}(G:g≠0)(X:1<‖x‖)
    (E:upper u=(g:ℂ)*(x+x⁻¹)):
    circleMean (weightedRes g u)=2*(g:ℂ)*x⁻¹:=by
  have A:Integrable (bareRes g u) circleMeasure:=((bareRes_cont g u).intervalIntegrable _ _).1
  have B:Integrable (cphase g) circleMeasure:=((show Continuous (cphase g) by unfold cphase;fun_prop).intervalIntegrable _ _).1
  have C:Integrable (fun _:ℝ=>upper u) circleMeasure:=integrable_const _
  have D:Integrable (fun θ=>(4*(g:ℂ)^2-(upper u)^2)*bareRes g u θ) circleMeasure:=A.const_mul _
  have H:=actual_resolvent_mean (Complex.ofReal_ne_zero.mpr G) X E
  change circleMean (bareRes g u)=_ at H
  unfold circleMean at *
  simp_rw [weighted_point]
  have E1:=integral_add (D.add C) B
  have E2:=integral_add D C
  simp only [Pi.add_apply] at E1 E2
  rw [E1,E2,integral_const_mul]
  rw [show (∫θ:ℝ,upper u ∂circleMeasure)=((2*π:ℝ):ℂ)*upper u by
    rw [integral_const];change (circleMeasure Set.univ).toReal • upper u=_;rw [circle_mass,Complex.real_smul] ]
  have S:=angle_cos_zero g
  unfold circleMean at S
  have T:(2*(π:ℂ))⁻¹*((2*π:ℝ):ℂ)=1:=by push_cast;field_simp [pi_ne_zero]
  calc
    _=(4*(g:ℂ)^2-(upper u)^2)*((2*(π:ℂ))⁻¹*(∫θ,bareRes g u θ ∂circleMeasure))+
      ((2*(π:ℂ))⁻¹*((2*π:ℝ):ℂ))*upper u+(2*(π:ℂ))⁻¹*(∫θ,cphase g θ ∂circleMeasure):=by ring
    _=_:=by
      rw [H,T,S,one_mul,add_zero,E]
      have N:x≠0:=norm_pos_iff.mp (by linarith)
      have K:x-x⁻¹≠0:=exterior_difference_ne X
      have J:4*(g:ℂ)^2-((g:ℂ)*(x+x⁻¹))^2= -((g:ℂ)*(x-x⁻¹))^2:=by field_simp [N];ring
      rw [J,pow_two,neg_mul,mul_assoc,mul_inv_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr G) K),mul_one]
      ring

def energyKernel(g u θ:ℝ):ℝ:=4*g^2*Real.sin θ^2/((u-shift g θ)^2+1/4)
def bareEnergy(g u:ℝ):ℝ:=(2*π)⁻¹*∫θ,energyKernel g u θ ∂circleMeasure

theorem bareEnergy_exact {g u:ℝ}{x:ℂ}(G:g≠0)(X:1<‖x‖)
    (E:upper u=(g:ℂ)*(x+x⁻¹)):
    bareEnergy g u= -4*g*(x⁻¹).im:=by
  have T:=congrArg Complex.im (weighted_mean g u G X E)
  have A:Integrable (weightedRes g u) circleMeasure:=
    (((show Continuous (fun θ:ℝ=>((4*g^2*Real.sin θ^2:ℝ):ℂ)) by fun_prop).mul (bareRes_cont g u)).intervalIntegrable _ _).1
  unfold circleMean at T
  rw [show 2*(π:ℂ)=((2*π:ℝ):ℂ) by push_cast;ring,←Complex.ofReal_inv,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at T
  have J:=integral_im A
  change (∫θ,(weightedRes g u θ).im ∂circleMeasure)=(∫θ,weightedRes g u θ ∂circleMeasure).im at J
  rw [←J] at T
  have F:(fun θ=>(-2:ℝ)*(weightedRes g u θ).im)=energyKernel g u:=by
    funext θ
    unfold weightedRes bareRes
    rw [show upper u-cphase g θ=((u-shift g θ:ℝ):ℂ)+I/2 by unfold upper cphase shift;push_cast;ring,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,source_im]
    unfold cauchyOne energyKernel
    field_simp [pi_ne_zero,show (u-shift g θ)^2+1/4≠0 by positivity]
    <;>ring
  unfold bareEnergy
  rw [←F,integral_const_mul]
  have H: (2*(g:ℂ)*x⁻¹).im=2*g*(x⁻¹).im:=by
    rw [show 2*(g:ℂ)=((2*g:ℝ):ℂ) by push_cast;ring,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rw [H] at T
  linarith

#print axioms weighted_mean
#print axioms bareEnergy_exact
end AdS5CFT4.Perturbative.BDSBare
