import AdS5CFT4.Perturbative.TorusGSOModularS
import AdS5CFT4.Perturbative.TorusGSOModularEtaT

/-! Keep the three nonzero even-spin-structure blocks separately:
their covariance is not a consequence of the vanishing GSO sum.
The physical eight-boson/four-complex-fermion determinant input
is the same as in TorusGSOVacuum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex

def block3(τ:ℂ):ℂ:=theta3 τ^4/ModularForm.eta τ^12
def block4(τ:ℂ):ℂ:=theta4 τ^4/ModularForm.eta τ^12
def block2(τ:ℂ):ℂ:=theta2 τ^4/ModularForm.eta τ^12

theorem block3_T(τ:ℂ):block3 (τ+1) = -block4 τ:=by
  unfold block3 block4
  rw [theta3_T,eta_T,mul_pow,etaTphase_twelve]
  ring

theorem block4_T(τ:ℂ):block4 (τ+1) = -block3 τ:=by
  unfold block3 block4
  rw [theta4_T,eta_T,mul_pow,etaTphase_twelve]
  ring

theorem block2_T(τ:ℂ):block2 (τ+1) = block2 τ:=by
  unfold block2
  rw [theta2_T,eta_T,mul_pow,mul_pow,etaTphase_twelve,Tphase_four]
  ring

theorem source_S_weight {τ:ℂ}(h:0<τ.im)(x:ℂ):
    (Sroot τ*x)^4/(EtaSroot τ*ModularForm.eta τ)^12=
      (τ^4)⁻¹*(x^4/ModularForm.eta τ^12):=by
  have A: Sroot τ^4=(-I*τ)^2:=by rw [show 4=2*2 by decide,pow_mul,Sroot_sq]
  have B: EtaSroot τ^12=(-I*τ)^6:=by rw [show 12=2*6 by decide,pow_mul,eta_root_sq]
  rw [mul_pow,mul_pow,A,B]
  have ht:=upper_ne_zero h
  have he:=ModularForm.eta_ne_zero h
  have H:(-I*τ)^6=(-I*τ)^2*τ^4:=by
    rw [mul_pow,mul_pow]
    norm_num [I_sq,I_pow_four]
    ring
  rw [H]
  field_simp [ht,he,I_ne_zero]
  <;>ring

theorem block3_S {τ:ℂ}(h:0<τ.im):block3 (Sarg τ)=(τ^4)⁻¹*block3 τ:=by
  unfold block3
  rw [theta3_S h,eta_S h,source_S_weight h]

theorem block4_S {τ:ℂ}(h:0<τ.im):block4 (Sarg τ)=(τ^4)⁻¹*block2 τ:=by
  unfold block4 block2
  rw [theta4_S h,eta_S h,source_S_weight h]

theorem block2_S {τ:ℂ}(h:0<τ.im):block2 (Sarg τ)=(τ^4)⁻¹*block4 τ:=by
  unfold block2 block4
  rw [theta2_S h,eta_S h,source_S_weight h]

def GSOeven(τ:ℂ):ℂ:=(block3 τ-block4 τ-block2 τ)/2

theorem actual_GSO_even(τ:ℂ):GSOeven τ=chiralVacuum τ:=by
  unfold GSOeven block3 block4 block2 chiralVacuum
  rw [theta1_zero]
  ring

theorem GSO_T(τ:ℂ):GSOeven (τ+1)=GSOeven τ:=by
  unfold GSOeven
  rw [block3_T,block4_T,block2_T]
  ring

theorem GSO_S {τ:ℂ}(h:0<τ.im):GSOeven (Sarg τ)=(τ^4)⁻¹*GSOeven τ:=by
  unfold GSOeven
  rw [block3_S h,block4_S h,block2_S h]
  ring

#print axioms block3_S
#print axioms block4_S
#print axioms block2_S
#print axioms GSO_S
#print axioms GSO_T
end AdS5CFT4.Perturbative.GSO
