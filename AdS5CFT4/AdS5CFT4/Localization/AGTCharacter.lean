import AdS5CFT4.Localization.AGTVirasoroTrace
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.PiTopology
/-! Actual all-level graded trace coefficients (ordinary partition
counts) have the precise formal generating Euler-product inverse.
Use Mathlib's genuine partition count and product convergence in
the coefficient topology; no extrapolation from low dimensions.
The analytic disc evaluation is separate. -/
noncomputable section
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology
namespace AdS5CFT4.Localization.AGT

def traceSeries:ℂ⟦X⟧:=PowerSeries.mk (fun n↦(Fintype.card (Nat.Partition n):ℂ))
theorem trace_coeff(n:ℕ):traceSeries.coeff n=Fintype.card (Nat.Partition n):=by simp [traceSeries]
lemma gen_exact:Nat.Partition.genFun (R:=ℂ) (fun _ _↦1)=traceSeries:=by
  ext n
  simp [Nat.Partition.coeff_genFun,trace_coeff,Finsupp.prod]
def geomFactor(i:ℕ):ℂ⟦X⟧:=∑' j:ℕ,((X:ℂ⟦X⟧)^(i+1))^j
lemma geom_zero_const(i:ℕ):constantCoeff ((X:ℂ⟦X⟧)^(i+1))=0:=by simp
lemma geom_mul(i:ℕ):geomFactor i*(1-(X:ℂ⟦X⟧)^(i+1))=1:=by
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (geom_zero_const i)
lemma geom_factor(i:ℕ):geomFactor i=1+∑'j:ℕ,((X:ℂ⟦X⟧)^((i+1)*(j+1))):=by
  unfold geomFactor
  rw [(WithPiTopology.summable_pow_of_constantCoeff_eq_zero (geom_zero_const i)).tsum_eq_zero_add]
  simp only [pow_zero,pow_mul]
theorem actual_char_product:HasProd geomFactor traceSeries:=by
  have H:=Nat.Partition.hasProd_genFun (R:=ℂ) (fun _ _↦1)
  rw [gen_exact] at H
  rw [show geomFactor=(fun i:ℕ↦1+∑'j:ℕ,((X:ℂ⟦X⟧)^((i+1)*(j+1)))) from funext geom_factor]
  simpa only [one_smul] using H
theorem denominator_inverse:
    traceSeries*(∏' i:ℕ,((1:ℂ⟦X⟧)-X^(i+1)))=1:=by
  have H:=actual_char_product.mul (WithPiTopology.multipliable_one_sub_X_pow ℂ).hasProd
  have E:(fun i:ℕ↦geomFactor i*(1-X^(i+1)))=fun _↦(1:ℂ⟦X⟧):=funext geom_mul
  rw [E] at H
  exact H.unique hasProd_one
#print axioms actual_char_product
#print axioms denominator_inverse
end AdS5CFT4.Localization.AGT
