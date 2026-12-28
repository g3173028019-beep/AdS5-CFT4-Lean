import AdS5CFT4.Perturbative.TorusGSOVacuum

/-! Exact modular T transformation of actual theta series:
the spin-structure permutation comes from integer charge parity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex

theorem exp_chargeSign(n:ℤ):
    cexp ((Real.pi:ℂ)*I*(n:ℂ))=chargeSign n:=by
  let k:=n/2
  by_cases h:n%2=0
  · have H:n=2*k:=by dsimp [k];omega
    have E:(Real.pi:ℂ)*I*(n:ℂ)=(k:ℂ)*(2*Real.pi*I):=by
      rw [H];push_cast;ring
    rw [E,Complex.exp_int_mul_two_pi_mul_I]
    simp [chargeSign,h]
  · have H:n=2*k+1:=by dsimp [k];omega
    have E:(Real.pi:ℂ)*I*(n:ℂ)=(k:ℂ)*(2*Real.pi*I)+(Real.pi:ℂ)*I:=by
      rw [H];push_cast;ring
    rw [E,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I]
    simp [chargeSign,h]

theorem square_parity(n:ℤ):n^2%2=n%2:=by
  rw [pow_two,Int.mul_emod]
  have H:n%2=0∨n%2=1:=by omega
  rcases H with H|H <;>simp [H]

theorem consecutive_even(n:ℤ):(n^2+n)%2=0:=by
  rw [Int.add_emod,square_parity]
  have H:n%2=0∨n%2=1:=by omega
  rcases H with H|H <;>simp [H]

theorem sign_squared(n:ℤ):chargeSign n*chargeSign n=1:=by
  unfold chargeSign
  split <;>norm_num

theorem one3_T (τ:ℂ)(n:ℤ):one3 (τ+1) n=one4 τ n:=by
  unfold one3 one4
  have E:(Real.pi:ℂ)*I*(τ+1)*(n:ℂ)^2=(Real.pi:ℂ)*I*((n^2:ℤ):ℂ)+(Real.pi:ℂ)*I*τ*(n:ℂ)^2:=by
    push_cast;ring
  rw [E,Complex.exp_add,exp_chargeSign,chargeSign,square_parity]
  rfl

theorem one4_T (τ:ℂ)(n:ℤ):one4 (τ+1) n=one3 τ n:=by
  unfold one4
  rw [one3_T,one4,←mul_assoc,sign_squared,one_mul]

def Tphase:ℂ:=cexp ((Real.pi:ℂ)*I/4)

theorem one2_T (τ:ℂ)(n:ℤ):one2 (τ+1) n=Tphase*one2 τ n:=by
  unfold one2 Tphase
  have E:(Real.pi:ℂ)*I*(τ+1)*((n:ℂ)+1/2)^2=
      (Real.pi:ℂ)*I*((n^2+n:ℤ):ℂ) + ((Real.pi:ℂ)*I/4 +
        (Real.pi:ℂ)*I*τ*((n:ℂ)+1/2)^2):=by
    push_cast;ring
  rw [E,Complex.exp_add,exp_chargeSign,chargeSign,if_pos (consecutive_even n),one_mul,Complex.exp_add]

theorem theta3_T(τ:ℂ):theta3 (τ+1)=theta4 τ:=by
  unfold theta3 theta4
  simp_rw [one3_T]

theorem theta4_T(τ:ℂ):theta4 (τ+1)=theta3 τ:=by
  unfold theta3 theta4
  simp_rw [one4_T]

theorem theta2_T(τ:ℂ):theta2 (τ+1)=Tphase*theta2 τ:=by
  unfold theta2
  simp_rw [one2_T,tsum_mul_left]

theorem Tphase_four:Tphase^4 = -1:=by
  unfold Tphase
  rw [←Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 1
  congr 1
  ring

theorem theta4_mathlib(τ:ℂ):theta4 τ=jacobiTheta₂ (1/2) τ:=by
  unfold theta4 jacobiTheta₂
  apply tsum_congr
  intro n
  unfold one4 one3 jacobiTheta₂_term
  rw [←exp_chargeSign,←Complex.exp_add]
  congr 1
  ring

theorem theta3_mathlib(τ:ℂ):theta3 τ=jacobiTheta₂ 0 τ:=by
  unfold theta3 jacobiTheta₂
  simp_rw [one3_mathlib]

theorem theta2_mathlib(τ:ℂ):
    theta2 τ=cexp ((Real.pi:ℂ)*I*τ/4)*jacobiTheta₂ (τ/2) τ:=by
  unfold theta2 jacobiTheta₂
  simp_rw [one2_mathlib,tsum_mul_left]

#print axioms theta2_T
#print axioms theta3_T
#print axioms theta4_T
#print axioms theta4_mathlib
end AdS5CFT4.Perturbative.GSO
