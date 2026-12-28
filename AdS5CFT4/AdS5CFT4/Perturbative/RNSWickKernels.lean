import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Actual holomorphic reciprocal kernels of the free RNS
world-sheet. Free normal-ordered Gaussian Wick rule and the
canonical inverse-kinetic contractions are physical quantization
inputs. Differentiation of the complex pole and every permutation
sign of its finite bilinear contractions will be measured, not
substituted from a central-charge table. -/
noncomputable section
namespace AdS5CFT4.Perturbative.RNS
open Complex

def pole (q:ℕ)(z w:ℂ):ℂ:=1/(z-w)^q

theorem pole_deriv_z(q:ℕ){z w:ℂ}(h:z≠w):
    HasDerivAt (fun x=>pole (q+1) x w) (-((q+1:ℕ):ℂ)/(z-w)^(q+2)) z:=by
  have A:=((hasDerivAt_id z).sub_const w).pow (q+1)
  have B:=A.inv (pow_ne_zero _ (sub_ne_zero.mpr h))
  convert B using 1
  · funext x; simp [pole,one_div]
  · simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp [sub_ne_zero.mpr h] <;>simp [pow_add,pow_succ] <;>ring

theorem pole_deriv_w(q:ℕ){z w:ℂ}(h:z≠w):
    HasDerivAt (fun x=>pole (q+1) z x) (((q+1:ℕ):ℂ)/(z-w)^(q+2)) w:=by
  have A:=((hasDerivAt_id w).const_sub z).pow (q+1)
  have B:=A.inv (pow_ne_zero _ (sub_ne_zero.mpr h))
  convert B using 1
  · funext x; simp [pole,one_div]
  · simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp [sub_ne_zero.mpr h] <;>simp [pow_add,pow_succ] <;>ring

/-- Coefficient after m z-derivatives and n w-derivatives of
the canonical simple pole. -/
def derivativeFactor(m n:ℕ):ℂ:=(-1:ℂ)^m*((m+n).factorial:ℂ)
def differentiatedPole(m n:ℕ)(z w:ℂ):ℂ:=derivativeFactor m n*pole (1+m+n) z w

theorem derived_simple(z w:ℂ):differentiatedPole 0 0 z w=pole 1 z w:=by
  simp [differentiatedPole,derivativeFactor]

theorem actual_next_z(m n:ℕ){z w:ℂ}(h:z≠w):
    HasDerivAt (fun x=>differentiatedPole m n x w) (differentiatedPole (m+1) n z w) z:=by
  have A:1+m+n=m+n+1:=by omega
  unfold differentiatedPole
  rw [A,show 1+(m+1)+n=m+n+2 by omega]
  convert (pole_deriv_z (m+n) h).const_mul (derivativeFactor m n) using 1
  unfold derivativeFactor pole
  rw [show m+1+n=(m+n)+1 by omega,Nat.factorial_succ,pow_succ]
  push_cast
  ring

theorem actual_next_w(m n:ℕ){z w:ℂ}(h:z≠w):
    HasDerivAt (fun x=>differentiatedPole m n z x) (differentiatedPole m (n+1) z w) w:=by
  have A:1+m+n=m+n+1:=by omega
  unfold differentiatedPole
  rw [A,show 1+m+(n+1)=m+n+2 by omega]
  convert (pole_deriv_w (m+n) h).const_mul (derivativeFactor m n) using 1
  unfold derivativeFactor pole
  rw [←Nat.add_assoc,Nat.factorial_succ]
  push_cast
  ring

def fermionSign(odd:Bool):ℂ:=if odd then -1 else 1

theorem sign_square (odd:Bool):fermionSign odd^2=1:=by cases odd <;> norm_num [fermionSign]

/-- For a Wick contraction between positions i<j, moving
the second field past j-i-1 intervening identical-parity
fields multiplies the product by the literal graded exchange
sign once for each move. -/
def moveSign(odd:Bool)(i j:ℕ):ℂ:=∏ _k∈Finset.range (j-i-1),fermionSign odd

theorem move_sign_pow(odd:Bool)(i j:ℕ):
    moveSign odd i j=fermionSign odd^(j-i-1):=by simp [moveSign]

theorem nested_sign(odd:Bool):moveSign odd 0 3*moveSign odd 0 1=1:=by
  simp [move_sign_pow,sign_square]

theorem crossed_sign(odd:Bool):moveSign odd 0 2*moveSign odd 0 1=fermionSign odd:=by
  simp [move_sign_pow]

/-- Remaining ordered pair from the (0,3) single contraction
is C(z) B(w), so restoring B,C order incurs one exchange.
The (1,2) contraction already leaves B(z) C(w). -/
theorem nested_single_sign(odd:Bool):moveSign odd 0 3*fermionSign odd=fermionSign odd:=by
  simp [move_sign_pow,sign_square]

theorem adjacent_single_sign(odd:Bool):moveSign odd 1 2=1:=by
  simp [move_sign_pow]

#print axioms actual_next_z
#print axioms actual_next_w
#print axioms nested_sign
#print axioms crossed_sign
end AdS5CFT4.Perturbative.RNS
