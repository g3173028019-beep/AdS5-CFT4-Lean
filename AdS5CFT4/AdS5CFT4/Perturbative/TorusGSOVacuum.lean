import AdS5CFT4.Perturbative.TorusGSOParitySum
import AdS5CFT4.Perturbative.TorusDomainGeometry
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-! Ten-dimensional supersymmetric type-IIB vacuum.
The input is the transverse GSO-projected worldsheet determinant
and the common zero-mode measure (e.g. arXiv:0912.0057, Eq. 35–36).
The parity cancellation of that actual determinant is derived here.
This is a flat-space vacuum result, not the interacting AdS RR torus
or the vanishing of inserted scattering amplitudes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex MeasureTheory
open scoped UpperHalfPlane MatrixGroups Modular

def reflect : ℤ≃ℤ where
  toFun n:=-n-1
  invFun n:=-n-1
  left_inv n:=by dsimp;omega
  right_inv n:=by dsimp;omega

def one1 (τ:ℂ)(n:ℤ):ℂ:=(-I)*chargeSign n*one2 τ n
def theta1 (τ:ℂ):ℂ:=∑' n:ℤ,one1 τ n

theorem one1_abs {τ:ℂ}(h:0<τ.im):Summable (fun n=>‖one1 τ n‖):=by
  simp_rw [one1,norm_mul,norm_neg,norm_I,chargeSign_norm,one_mul]
  exact one2_abs h

theorem reflect_sign(n:ℤ):chargeSign (reflect n) = -chargeSign n:=by
  change chargeSign (-n-1) = -chargeSign n
  by_cases h:n%2=0
  · have H:(-n-1)%2≠0:=by omega
    simp [chargeSign,h,H]
  · have H:(-n-1)%2=0:=by omega
    simp [chargeSign,h,H]

theorem reflect_one2 (τ:ℂ)(n:ℤ):one2 τ (reflect n)=one2 τ n:=by
  change cexp ((Real.pi:ℂ)*I*τ*(((-n-1:ℤ):ℂ)+1/2)^2)=_
  unfold one2
  congr 1
  push_cast
  ring

theorem reflect_one1 (τ:ℂ)(n:ℤ):one1 τ (reflect n) = -one1 τ n:=by
  rw [one1,reflect_sign,reflect_one2,one1]
  ring

theorem theta1_zero(τ:ℂ):theta1 τ=0:=by
  unfold theta1
  have H:=reflect.tsum_eq (one1 τ)
  simp_rw [reflect_one1] at H
  rw [tsum_neg] at H
  linear_combination -(1/2:ℂ)*H

/-- The eight transverse bosons supply η⁻⁸; SO(8) chiral
characters from the GSO spin structures supply 1/(2η⁴).
The determinant formula itself is physical input. -/
def chiralVacuum (τ:ℂ):ℂ:=
  (theta3 τ^4-theta4 τ^4-theta2 τ^4-theta1 τ^4)/(2*ModularForm.eta τ^12)

theorem physical_denominator_ne {τ:ℂ}(h:0<τ.im):
    2*ModularForm.eta τ^12≠0:=
  mul_ne_zero (by norm_num) (pow_ne_zero _ (ModularForm.eta_ne_zero h))

theorem chiral_vacuum_zero {τ:ℂ}(h:0<τ.im):chiralVacuum τ=0:=by
  unfold chiralVacuum
  rw [jacobi_abstruse h,theta1_zero]
  simp

def IIBVacuumDensity (z:ℍ):ℝ:=
  ‖chiralVacuum (z:ℂ)‖^2 / z.im^4

theorem vacuum_density_zero(z:ℍ):IIBVacuumDensity z=0:=by
  unfold IIBVacuumDensity
  rw [chiral_vacuum_zero z.im_pos]
  simp

/-- Actual fundamental domain and invariant measure, including
the zero-mode τ₂⁻⁴ factor. Normalization volume is irrelevant to
this exact cancellation. -/
theorem torus_vacuum_integral_zero:
    ∫ z:ℍ in ModularGroup.fd,IIBVacuumDensity z=0:=by
  simp_rw [vacuum_density_zero]
  exact integral_zero ℍ ℝ

#print axioms theta1_zero
#print axioms physical_denominator_ne
#print axioms torus_vacuum_integral_zero
end AdS5CFT4.Perturbative.GSO
