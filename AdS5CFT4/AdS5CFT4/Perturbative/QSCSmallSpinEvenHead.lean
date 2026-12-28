import AdS5CFT4.Perturbative.QSCSmallSpinEvenGluing
/-! Finite measured Laurent head at arbitrary even twist.
Its exterior leading coefficient is the highest retained odd
Bessel moment, established via the actual reversed polynomial
and its value at the inverse-coordinate origin. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Set Finset
open scoped Topology

theorem pow_inv_cancel(z:ℂ)(Z:z≠0)(n:ℕ):z^n*(z⁻¹)^n=1:=by
  rw [←mul_pow,mul_inv_cancel₀ Z,one_pow]

theorem pow_balance(z:ℂ)(Z:z≠0)(a b:ℕ)(H:a≤b):
    z^a*(z⁻¹)^b=(z⁻¹)^(b-a):=by
  rw [show b=a+(b-a) by omega,pow_add,←mul_assoc,pow_inv_cancel z Z a,one_mul]
  congr 1
  omega

theorem pow_balance_reverse(z:ℂ)(Z:z≠0)(a b:ℕ)(H:b≤a):
    z^a*(z⁻¹)^b=z^(a-b):=by
  have E:=pow_balance z⁻¹ (inv_ne_zero Z) b a H
  simpa only [inv_inv,mul_comm] using E

def reverseHead(c:ℝ)(k:ℕ)(w:ℂ):ℂ:=∑n ∈ range (k+1),Icoeff c (2*n+1)*w^(2*(k-n))

theorem head_normalization(c:ℝ)(k:ℕ)(z:ℂ)(Z:z≠0):
    (z⁻¹)^(2*k+1)*oddHead c (k+1) z=reverseHead c k z⁻¹:=by
  unfold oddHead reverseHead
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n N
  have K:n≤k:=by simpa using N
  calc
    _=Icoeff c (2*n+1)*(z^(2*n+1)*(z⁻¹)^(2*k+1)):=by ring
    _=Icoeff c (2*n+1)*(z⁻¹)^((2*k+1)-(2*n+1)):=by
      rw [pow_balance z Z (2*n+1) (2*k+1) (by omega)]
    _=_:=by congr 2;omega

theorem reverseHead_zero(c:ℝ)(k:ℕ):reverseHead c k 0=Icoeff c (2*k+1):=by
  unfold reverseHead
  rw [Finset.sum_eq_single k]
  · simp
  · intro n N NE
    have K:n<k:=by have E:=Finset.mem_range.mp N;omega
    simp [show 2*(k-n)≠0 by omega]
  · simp

theorem reverseHead_cont(c:ℝ)(k:ℕ):Continuous (reverseHead c k):=by
  unfold reverseHead
  fun_prop

theorem Pfour_scaled(c:ℝ)(k:ℕ)(ε z:ℂ)(C:0<c)(Z:z≠0):
    (z⁻¹)^k*Pfour c (k+1) ε z=
      ε*((z⁻¹)^(2*(k+1))*tailRegular c (k+1) z⁻¹-
        (z⁻¹)^(2*k+1)*oddMinus c z-reverseHead c k z⁻¹):=by
  rw [Pfour_compact c (k+1) ε z C]
  have A:(z⁻¹)^k*z^(k+1)*oddTail c (k+1) z⁻¹=
      (z⁻¹)^(2*(k+1))*tailRegular c (k+1) z⁻¹:=by
    rw [show (z⁻¹)^k*z^(k+1)=z by rw [mul_comm,pow_balance_reverse z Z (k+1) k (by omega),
      show k+1-k=1 by omega,pow_one],oddTail_factored,←mul_assoc]
    have H:=pow_balance z Z 1 (2*(k+1)+1) (by omega)
    rw [pow_one,show 2*(k+1)+1-1=2*(k+1) by omega] at H
    rw [H]
  have B:(z⁻¹)^k*(z⁻¹)^(k+1)=(z⁻¹)^(2*k+1):=by rw [←pow_add];congr 1;omega
  calc
    _=ε*((z⁻¹)^k*z^(k+1)*oddTail c (k+1) z⁻¹-
      ((z⁻¹)^k*(z⁻¹)^(k+1))*oddMinus c z-
      ((z⁻¹)^k*(z⁻¹)^(k+1))*oddHead c (k+1) z):=by ring
    _=_:=by rw [A,B,head_normalization c k z Z]

#print axioms Pfour_scaled
#print axioms reverseHead_zero
end AdS5CFT4.Perturbative.QSC.SmallSpin
