import AdS5CFT4.SUSY.PWMMFermion
import AdS5CFT4.SUSY.ClassicalSYMFermionPair
/-! The true curvature-induced Dirac mass also occurs in the original
finite-colour odd kinetic pairing, not just a commuting-spinor
proxy. Use actual degree-two exterior algebra trace from the
classical action formalization, so all Grassmann signs remain valid. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.PWMM
open ClassicalSYM AdS4CFT3.OneLoop.Frame
open scoped Quaternion
variable {N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V]
lemma pair_matrix_add(A B:M32)(X Y:OddSpin N V):
 spinPair (A+B) X Y=spinPair A X Y+spinPair B X Y:=by
 simp [spinPair,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
lemma pair_matrix_zero(X Y:OddSpin N V):spinPair (0:M32) X Y=0:=by simp [spinPair]
lemma pair_matrix_smul(c:ℂ)(A:M32)(X Y:OddSpin N V):
 spinPair (c • A) X Y=c • spinPair A X Y:=by
 simp [spinPair,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
lemma pair_matrix_sum {ι:Type*}(S:Finset ι)(A:ι→M32)(X Y:OddSpin N V):
 spinPair (∑i∈S,A i) X Y=∑i∈S,spinPair (A i) X Y:=by
 classical
 induction S using Finset.induction_on with
 | empty => simp [pair_matrix_zero]
 | insert i S h ih => rw [Finset.sum_insert h,Finset.sum_insert h,pair_matrix_add,ih]
def curvedMassPair(R:ℝ)(q:H)(ψ:OddSpin N V):Grass ℂ V:=
 ∑i:Fin 3,spinPair (chargeC*Cylinder.sp i) ψ (spinAct (spin R q i) ψ)
theorem actual_curved_mass_pair(R:ℝ)(hr:R≠0){q:H}(hq:‖q‖=1)(ψ:OddSpin N V):
 curvedMassPair R q ψ=(fermionMass R:ℂ) • spinPair (chargeC*Cylinder.vol) ψ ψ:=by
 unfold curvedMassPair
 simp_rw [spinPair_comp,mul_assoc,←pair_matrix_sum,←Matrix.mul_sum]
 rw [actual_mass_matrix R hr hq,mul_smul_comm,pair_matrix_smul]
#print axioms actual_curved_mass_pair
end AdS5CFT4.SUSY.IIBSpin.PWMM
