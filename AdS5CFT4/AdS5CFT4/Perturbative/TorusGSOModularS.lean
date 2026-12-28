import AdS5CFT4.Perturbative.TorusGSOModularT
import Mathlib.NumberTheory.ModularForms.Discriminant

/-! S transformation from Mathlib's convergent Gaussian Poisson
summation identity. Keep the actual principal complex square root
and show squared normalization explicitly. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex

def Sarg(τ:ℂ):ℂ:= -1/τ
def Sroot(τ:ℂ):ℂ:=(-I*τ)^(1/2:ℂ)

theorem upper_ne_zero {τ:ℂ}(h:0<τ.im):τ≠0:=by
  intro H
  rw [H] at h
  simpa using h

theorem Sroot_ne {τ:ℂ}(h:0<τ.im):Sroot τ≠0:=by
  unfold Sroot
  rw [Ne, cpow_eq_zero_iff,not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (upper_ne_zero h))

theorem Sroot_sq (τ:ℂ):Sroot τ^2= -I*τ:=by
  unfold Sroot
  rw [←cpow_mul_nat]
  norm_num

theorem theta3_S {τ:ℂ}(h:0<τ.im):theta3 (Sarg τ)=Sroot τ*theta3 τ:=by
  simp_rw [theta3_mathlib]
  have H:=jacobiTheta₂_functional_equation 0 τ
  simp only [zero_pow two_ne_zero,mul_zero,zero_div,exp_zero,mul_one] at H
  change jacobiTheta₂ 0 τ = 1/Sroot τ*jacobiTheta₂ 0 (Sarg τ) at H
  rw [H]
  field_simp [Sroot_ne h]

theorem theta4_S {τ:ℂ}(h:0<τ.im):theta4 (Sarg τ)=Sroot τ*theta2 τ:=by
  rw [theta4_mathlib,theta2_mathlib]
  have H:=jacobiTheta₂_functional_equation (τ/2) τ
  have E:-(Real.pi:ℂ)*I*(τ/2)^2/τ = -((Real.pi:ℂ)*I*τ/4):=by
    field_simp [upper_ne_zero h];ring
  have F:τ/2/τ=(1/2:ℂ):=by field_simp [upper_ne_zero h]
  rw [E,F,Complex.exp_neg] at H
  change jacobiTheta₂ (τ/2) τ = 1/Sroot τ*(cexp ((Real.pi:ℂ)*I*τ/4))⁻¹*
    jacobiTheta₂ (1/2) (Sarg τ) at H
  rw [H]
  field_simp [Sroot_ne h,Complex.exp_ne_zero]

theorem theta2_S {τ:ℂ}(h:0<τ.im):theta2 (Sarg τ)=Sroot τ*theta4 τ:=by
  rw [theta2_mathlib,theta4_mathlib]
  have H:=jacobiTheta₂_functional_equation (1/2) τ
  have E:-(Real.pi:ℂ)*I*(1/2:ℂ)^2/τ=(Real.pi:ℂ)*I*Sarg τ/4:=by
    unfold Sarg
    ring
  have F:(1/2:ℂ)/τ= -(Sarg τ/2):=by unfold Sarg;ring
  rw [E,F,jacobiTheta₂_neg_left] at H
  change jacobiTheta₂ (1/2) τ = 1/Sroot τ*cexp ((Real.pi:ℂ)*I*Sarg τ/4)*
    jacobiTheta₂ (Sarg τ/2) (Sarg τ) at H
  rw [H]
  field_simp [Sroot_ne h]

def EtaSroot (τ:ℂ):ℂ:=(Complex.sqrt I)⁻¹*Complex.sqrt τ

theorem eta_S {τ:ℂ}(h:0<τ.im):
    ModularForm.eta (Sarg τ)=EtaSroot τ*ModularForm.eta τ:=by
  have H:=ModularForm.eta_comp_eq_csqrt_I_inv h
  simpa [EtaSroot,Sarg,mul_assoc] using H

theorem eta_root_sq (τ:ℂ):EtaSroot τ^2= -I*τ:=by
  unfold EtaSroot
  rw [mul_pow,inv_pow]
  unfold Complex.sqrt
  rw [←cpow_mul_nat,←cpow_mul_nat]
  norm_num [Complex.inv_I]

#print axioms theta2_S
#print axioms theta3_S
#print axioms theta4_S
#print axioms eta_S
#print axioms eta_root_sq
end AdS5CFT4.Perturbative.GSO
