import AdS5CFT4.Protected.NeutralTwistWardCoefficients
import AdS5CFT4.Protected.TwistTwoFiniteOPEPhysical
import AdS5CFT4.Protected.KonishiProtectedThreePoint
/-! Restore the original mixed ZX/Z Xbar external sources rather
than equating a charged harmonic coefficient to a unit neutral
OPE. At leading collinear order their true source polynomial
projects to z²/4 rather than z²/2; the group/mixed-leg and
spin normalization factors are genuine constants. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open MvPolynomial Real
open AdS5CFT4.Protected.HighSpin.FiniteOPE (P A B mixedExtract treeA tree_unit_binding)
open AdS5CFT4.Protected.HighSpin.Identical (unitSL2Square)
open AdS5CFT4.Protected.KonishiVertex (finiteKonishiCurve)

def mixedWardZero(z:ℝ):P:=C (1-z)*A^2+C (z^2-z)*A*B+C z*A

theorem actual_ward_carrier(z a b:ℝ)(ha:a≠0):
 a^2*AdS5CFT4.Protected.Ward2222.invariantPref 0 (1-z) (b/a) (1/a)=
 (1-z)*a^2+(z^2-z)*a*b+z*a:=by
 unfold AdS5CFT4.Protected.Ward2222.invariantPref
 field_simp [ha]
 ring

theorem actual_mixed_ward_carrier(z:ℝ)(y:Fin 4→ℝ)(ha:eval y A≠0):
 eval y (mixedWardZero z)=
 (eval y A)^2*AdS5CFT4.Protected.Ward2222.invariantPref 0 (1-z) (eval y B/eval y A) (1/eval y A):=by
 rw [actual_ward_carrier _ _ _ ha]
 simp [mixedWardZero]

theorem actual_mixed_ward_weight(z:ℝ):
 mixedExtract (mixedWardZero z)/4=z^2/4:=by
 norm_num [mixedWardZero,mixedExtract,A,B,pow_two,pderiv_mul,map_add,pderiv_C,pderiv_X,pderiv_one,
  Pi.single_apply,map_mul,eval_C,eval_X]

/-- The leading mother singlet raw coefficient is four times
the measured mixed charged coefficient at spin ell+2, and the
ordinary collinear-to-unit spin tensor conversion is 2^ell.
This is the independently measured tree charged source, with
the chosen physical long-block decomposition. -/
def neutralUnitSquare(N r:ℕ):ℝ:=4*(2:ℝ)^(2*r)*treeA (2*r+2)/((N:ℝ)^2-1)

theorem actual_neutral_tree_normalization(N r:ℕ)(hN:2≤N):
 neutralUnitSquare N r=unitSL2Square N 2 (r+1)/4:=by
 rw [tree_unit_binding N (r+1) hN]
 unfold neutralUnitSquare
 rw [show 2*(r+1)=2*r+2 by omega,show 2*r+2+2=2*r+4 by omega,pow_add]
 ring

theorem independent_konishi_norm_match(N:ℕ)(hN:2≤N):
 neutralUnitSquare N 0=(finiteKonishiCurve N 2)^2:=by
 unfold neutralUnitSquare finiteKonishiCurve treeA
 norm_num
 rw [div_pow,mul_pow,sq_sqrt (by norm_num:0≤(3:ℝ)),sq_sqrt (by nlinarith [show (2:ℝ)≤N by exact_mod_cast hN])]
 norm_num [Nat.choose]
 have H:(N:ℝ)^2-1≠0:=by nlinarith [show (2:ℝ)≤N by exact_mod_cast hN]
 field_simp [H]

#print axioms actual_mixed_ward_weight
#print axioms actual_neutral_tree_normalization
#print axioms independent_konishi_norm_match
end AdS5CFT4.Protected.NeutralTwist
