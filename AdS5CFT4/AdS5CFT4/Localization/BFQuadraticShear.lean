import AdS5CFT4.Localization.BFHeisenberg
/-! Actual finite odd-level BF quadratic T shear (not only a charge
permutation). Work in the convention of plus electric shift T:(a,b)
→(a+b,b). The selected quadratic refinement at odd level uses
h+h=1; the even-level refinement/physical IIB anomaly is separate. -/
noncomputable section
open Complex ZMod Finset AddChar
namespace AdS5CFT4.Localization.BFQuadratic
open BFHeisenberg
variable {N:ℕ}[NeZero N]
def Tphase(h:ZMod N)(ψ:State N)(x:ZMod N):ℂ:=stdAddChar (-h*x^2)*ψ x
def Splus(ψ:State N)(x:ZMod N):ℂ:=∑y,stdAddChar (x*y)*ψ y
lemma odd_has_half(H:Odd N):∃h:ZMod N,h+h=1:=by
  obtain ⟨k,K⟩:=H
  refine ⟨(k:ZMod N)+1,?_⟩
  have E:=congrArg (fun n:ℕ↦(n:ZMod N)) K
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] at E
  linear_combination -E
lemma quadratic_difference(h b x:ZMod N)(H:h+h=1):
    -h*x^2=h*b^2+b*x-h*(x+b)^2:=by
  linear_combination (b*x)*H
theorem T_shift(h:ZMod N)(H:h+h=1)(a b:ZMod N)(ψ:State N)(x:ZMod N):
    Tphase h (W a b ψ) x=stdAddChar (h*b^2)*W (a+b) b (Tphase h ψ) x:=by
  unfold Tphase W e m
  rw [←mul_assoc,←map_add_eq_mul]
  simp_rw [←mul_assoc,←map_add_eq_mul]
  congr 1
  congr 1
  have E:=quadratic_difference h b x H
  linear_combination E
theorem T_electric(h a:ZMod N)(ψ:State N)(x:ZMod N):
    Tphase h (e a ψ) x=e a (Tphase h ψ) x:=by unfold Tphase e;ring
theorem T_inverse(h:ZMod N)(ψ:State N):Tphase (-h) (Tphase h ψ)=ψ:=by
  funext x
  unfold Tphase
  rw [←mul_assoc,←map_add_eq_mul]
  rw [show -(-h)*x^2+-h*x^2=0 by ring,map_zero_eq_one,one_mul]
/-- The positive Fourier convention matches S:(a,b)→(-b,a),
opposite to the earlier unnormalized Mathlib dft sign. -/
theorem Splus_e(a:ZMod N)(ψ:State N):Splus (e a ψ)=m a (Splus ψ):=by
  funext x
  unfold Splus e m
  apply sum_congr rfl
  intro y _
  rw [←mul_assoc,←map_add_eq_mul]
  congr 1
  congr 1
  ring
theorem Splus_m(b:ZMod N)(ψ:State N):Splus (m b ψ)=e (-b) (Splus ψ):=by
  funext x
  unfold Splus m e
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight b)
  intro y
  change stdAddChar (x*y)*ψ (y+b)=stdAddChar (-b*x)*(stdAddChar (x*(y+b))*ψ (y+b))
  rw [←mul_assoc,←map_add_eq_mul]
  congr 1
  congr 1
  ring
#print axioms odd_has_half
#print axioms T_shift
#print axioms T_inverse
#print axioms Splus_m
end AdS5CFT4.Localization.BFQuadratic
