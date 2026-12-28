import AdS5CFT4.Protected.NormalLinearIsometry
import AdS5CFT4.Protected.NormalHermiteMeasure
/-! Actual normal-ordered real Gaussian pair with arbitrary
linear transfer at the second insertion. This is used for the
separated F² and F∧F marginal free-field seeds; it is not a
replacement of the interacting QFT path integral by a measure. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open Finset Complex MvPolynomial MeasureTheory
open WickReal Frame AdS5CFT4.Perturbative.BargmannTransport
open scoped BigOperators Classical ComplexConjugate
variable {ι:Type*}[Fintype ι]
lemma single_measured(a b:ι→ℂ):Gaussian.inner (creation a) (creation b)=pairing a b:=by
 rw [←mul_one (creation a),measured_ca,lower_creation,show (1:P ι)=C (1:ℂ) by simp,constant_vac]
 simp
theorem quadratic_measured(a b c d:ι→ℂ):
 Gaussian.inner (creation a*creation b) (creation c*creation d)=
 pairing a c*pairing b d+pairing a d*pairing b c:=by
 rw [measured_ca,annihilation_mul,lower_creation,lower_creation,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right]
 rw [inner_scalarR,mul_comm (creation c),inner_scalarR,single_measured,single_measured]
theorem original_real_quad(a b c d:ι→ℂ):
 WickReal.gram (creation a*creation b) (creation c*creation d)=
 pairing a c*pairing b d+pairing a d*pairing b c:=by
 rw [all_polynomials,quadratic_measured]
def unitRow(i:ι)(j:ι):ℂ:=if i=j then 1 else 0
lemma unit_pair(i:ι)(v:ι→ℂ):pairing (unitRow i) v=v i:=by
 unfold pairing;rw [sum_eq_single i]
 · simp [unitRow]
 · intro j hj h;simp [unitRow,Ne.symm h]
 · simp
/-- Actual transfer in a finite-dimensional measured Wick polynomial.
No assumption of diagonal covariance or equal self contractions is
needed: normal ordering is performed at each insertion. -/
def quadPoly{α:Type*}[Fintype α](M:α→α→ℂ)(A:α→ι→ℂ):P ι:=
 ∑i:α,∑j:α,C (M i j)*(creation (A i)*creation (A j))
theorem quad_transfer{α:Type*}[Fintype α](M N:α→α→ℂ)(A B:α→ι→ℂ):
 WickReal.gram (quadPoly M A) (quadPoly N B)=
 ∑i:α,∑j:α,∑k:α,∑l:α,conj (M i j)*N k l*
   (pairing (A i) (B k)*pairing (A j) (B l)+pairing (A i) (B l)*pairing (A j) (B k)):=by
 rw [all_polynomials]
 unfold quadPoly
 simp_rw [inner_sum_left,inner_sum_right,inner_scalarL,inner_scalarR,quadratic_measured]
 try simp_rw [mul_sum]
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj
 apply sum_congr rfl;intro k hk
 apply sum_congr rfl;intro l hl
 ring
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.original_real_quad
#print axioms AdS5CFT4.Protected.Tau.quad_transfer
