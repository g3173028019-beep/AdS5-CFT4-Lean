import AdS5CFT4.Localization.MacdonaldLineOperator
/-! # First non-minuscule spherical-DAHA line in rank two
arXiv:2606.16660 (4.32–43),(5.31). The actual composition D₁²−D₂
subtracts a determinant shift from the reducible pair. This algebraic
operator is exact; its identification with the microscopic irreducible
boundary monopole-bubbling index is Conjecture 4.2 of that source.
-/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
variable {K:Type*} [Field K]
def A0(t:K)(x:Config K):K:=(t*x 0-x 1)/(x 0-x 1)
def A1(t:K)(x:Config K):K:=(t*x 1-x 0)/(x 1-x 0)
def B0(t:K)(x:Config K):K:=(x 1-t⁻¹*x 0)/(x 1-x 0)
def B1(t:K)(x:Config K):K:=(x 0-t⁻¹*x 1)/(x 0-x 1)
theorem plus_two(q t:K)(x:Config K)(f:Obs K):Hplus 2 q t f x=
    A0 t x*f (shift q 0 x)+A1 t x*f (shift q 1 x):=by
  simp [Hplus,plusCoef,A0,A1,sum_range_succ,prod_range_succ,show range 2={0,1} by decide,show ({0,1}:Finset ℕ).erase 1={0} by decide]
theorem minus_two(q t:K)(x:Config K)(f:Obs K):Hminus 2 q t f x=
    B0 t x*f (shift q⁻¹ 0 x)+B1 t x*f (shift q⁻¹ 1 x):=by
  simp [Hminus,minusCoef,B0,B1,sum_range_succ,prod_range_succ,show range 2={0,1} by decide,show ({0,1}:Finset ℕ).erase 1={0} by decide]
theorem reverse_A0{t:K}(ht:t≠0)(x:Config K):B0 t x=t⁻¹*A1 t x:=by
  unfold B0 A1
  by_cases H:x 1=x 0
  · simp [H]
  · field_simp [ht,sub_ne_zero.mpr H]
theorem reverse_A1{t:K}(ht:t≠0)(x:Config K):B1 t x=t⁻¹*A0 t x:=by
  unfold B1 A0
  by_cases H:x 0=x 1
  · simp [H]
  · field_simp [ht,sub_ne_zero.mpr H]
def h2(q t:K)(f:Obs K):Obs K:=fun x↦
  Hplus 2 q t (Hplus 2 q t f) x-t*f (shift q 1 (shift q 0 x))
def h2reverse(q t:K)(f:Obs K):Obs K:=fun x↦
  Hminus 2 q t (Hminus 2 q t f) x-t⁻¹*f (shift q⁻¹ 1 (shift q⁻¹ 0 x))
def C20(q t:K)(x:Config K):K:=A0 t x*A0 t (shift q 0 x)
def C02(q t:K)(x:Config K):K:=A1 t x*A1 t (shift q 1 x)
def C11(q t:K)(x:Config K):K:=A0 t x*A1 t (shift q 0 x)+A1 t x*A0 t (shift q 1 x)-t
def C20rev(q t:K)(x:Config K):K:=B0 t x*B0 t (shift q⁻¹ 0 x)
def C02rev(q t:K)(x:Config K):K:=B1 t x*B1 t (shift q⁻¹ 1 x)
def C11rev(q t:K)(x:Config K):K:=
    B0 t x*B1 t (shift q⁻¹ 0 x)+B1 t x*B0 t (shift q⁻¹ 1 x)-t⁻¹
theorem actual_second(q t:K)(f:Obs K)(x:Config K):
    h2 q t f x=C20 q t x*f (shift (q*q) 0 x)+
      C11 q t x*f (shift q 1 (shift q 0 x))+C02 q t x*f (shift (q*q) 1 x):=by
  unfold h2 C20 C11 C02
  simp_rw [plus_two]
  rw [shift_mul,shift_mul,shift_comm q q (by decide:0≠1)]
  ring
theorem actual_second_reverse(q t:K)(f:Obs K)(x:Config K):
    h2reverse q t f x=C20rev q t x*f (shift (q⁻¹*q⁻¹) 0 x)+
      C11rev q t x*f (shift q⁻¹ 1 (shift q⁻¹ 0 x))+
      C02rev q t x*f (shift (q⁻¹*q⁻¹) 1 x):=by
  unfold h2reverse C20rev C11rev C02rev
  simp_rw [minus_two]
  rw [shift_mul,shift_mul,shift_comm q⁻¹ q⁻¹ (by decide:0≠1)]
  ring
/-- Exactly the zero-shift coefficient in h₂ h₂^∨, including the screened
determinant contribution rather than evaluating the operator on a constant. -/
def secondReturn(q t:K)(x:Config K):K:=
    C20 q t x*C20rev q t (shift (q*q) 0 x)+
    C11 q t x*C11rev q t (shift q 1 (shift q 0 x))+
    C02 q t x*C02rev q t (shift (q*q) 1 x)
theorem determinant_subtraction(q t:K)(x:Config K):
    C11 q t x+t=A0 t x*A1 t (shift q 0 x)+A1 t x*A0 t (shift q 1 x):=by
  unfold C11;ring
#print axioms actual_second
#print axioms actual_second_reverse
#print axioms determinant_subtraction
end AdS5CFT4.Localization.MacdonaldLine
