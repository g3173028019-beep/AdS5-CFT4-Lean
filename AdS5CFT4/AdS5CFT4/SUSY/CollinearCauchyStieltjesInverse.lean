import AdS5CFT4.SUSY.CollinearCauchyFubini
import AdS5CFT4.SUSY.CompactPolynomialMeasurement
/-! First inverse stage: all integer collinear inversion moments
determine the actual Stieltjes transform almost everywhere on (0,1).
The exact shifted-Legendre sequence spans all polynomials, and compact
positive measure determinacy applies to the integrable Stieltjes
density obtained by genuine Fubini. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Polynomial Set Filter MeasureTheory RChannel MarginalSpin PositiveLightcone CrossedDO ComplexSpin
open scoped Topology Classical

def legendreSequence:Polynomial.Sequence ℝ where
  elems':=realLeg
  degree_eq' n:=by unfold realLeg;rw [degree_map_eq_of_injective Int.cast_injective,degree_shiftedLegendre]

lemma actual_stieltjes_positive{c:ℝ}{w:ℝ→ℝ}(Q:LogEndpointInput c w):
    ∀ᵐ t ∂unitMeasure,0≤stieltjes c w t:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  unfold stieltjes
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,Q.positive] with r hr P
  have Z:1-r∈UnitOpen:=⟨by linarith [hr.2,Q.range.2],by linarith [hr.1]⟩
  exact mul_nonneg P (actual_cauchyKernel_pos _ _ Z (Ioo_subset_Icc_self ht)).le

theorem actual_stieltjes_inverse{c:ℝ}{w v:ℝ→ℝ}
    (Q:LogEndpointInput c w)(R:LogEndpointInput c v)
    (H:∀n:ℕ,(∫r,w r*lcRealSeed ((n:ℝ)+1) (1-r) ∂endpointMeasure c)=
       (∫r,v r*lcRealSeed ((n:ℝ)+1) (1-r) ∂endpointMeasure c)):
    stieltjes c w=ᵐ[unitMeasure]stieltjes c v:=by
  have S:∀ᵐ t ∂unitMeasure,t∈Icc (0:ℝ) 1:=(ae_restrict_mem measurableSet_Ioo).mono fun t ht=>Ioo_subset_Icc_self ht
  apply actual_compact_polynomial_basis_determined unitMeasure S _ _
    (actual_stieltjes_integrable Q) (actual_stieltjes_integrable R)
    (actual_stieltjes_positive Q) (actual_stieltjes_positive R) legendreSequence
  intro n
  change (∫t,stieltjes c w t*(realLeg n).eval t ∂unitMeasure)=∫t,stieltjes c v t*(realLeg n).eval t ∂unitMeasure
  rw [actual_stieltjes_legendre_read Q n,actual_stieltjes_legendre_read R n,H]

#print axioms actual_stieltjes_inverse
end AdS5CFT4.SUSY.CollinearCauchy
