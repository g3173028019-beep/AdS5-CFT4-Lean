import AdS5CFT4.Localization.CoulombTorusSkewIntegral
import AdS5CFT4.Localization.CoulombTorusCellUnfold
/-! The actual full nonnegative protected double-periodic
coefficient has precisely the measured zero Fourier mode.
We use the true absolute lattice series, ENNReal Tonelli over
integer cells, and the independently integrated tilted plane.
No continuum approximation or interchange of singular limits. -/
noncomputable section
open Real Complex UpperHalfPlane MeasureTheory Set
open scoped ENNReal
namespace AdS5CFT4.Localization.CoulombTorus
open IIBR4Lattice (Lattice)

def cellCenter(τ:ℍ)(q:ℝ×ℝ):ℂ:=(q.1:ℂ)*(τ:ℂ)+q.2
def cellValue(τ:ℍ)(a b:ℝ)(q:ℝ×ℝ):ℝ:=sum 7 τ a b (cellCenter τ q)
def tileIndex:ℤ×ℤ≃Lattice:=(Equiv.neg (ℤ×ℤ)).trans (finTwoArrowEquiv ℤ).symm

theorem center_meas(τ:ℍ):Measurable (cellCenter τ):=by unfold cellCenter;fun_prop
theorem cell_meas(τ:ℍ)(a b:ℝ):Measurable (cellValue τ a b):=by
  unfold cellValue sum
  apply Measurable.tsum
  intro i;unfold term den cellCenter
  fun_prop

theorem physical_cell_nn(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(q:ℝ×ℝ):
    0≤physicalCellKernel τ a b q:=by unfold physicalCellKernel;have :=τ.im_pos;positivity
theorem cell_nn(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(q:ℝ×ℝ):0≤cellValue τ a b q:=by
  unfold cellValue sum
  exact tsum_nonneg (fun i=>by unfold term;have :=den_pos τ A B (cellCenter τ q) i;positivity)

theorem actual_tile_term(τ:ℍ)(a b:ℝ)(q:ℝ×ℝ)(i:ℤ×ℤ):
    term 7 τ a b (cellCenter τ q) (tileIndex i)=physicalCellKernel τ a b (translation i q):=by
  have E0:tileIndex i 0= -i.1:=rfl
  have E1:tileIndex i 1= -i.2:=rfl
  have H:cellCenter τ q-period τ (tileIndex i)=cellCenter τ (translation i q):=by
    unfold cellCenter period translation
    rw [E0,E1]
    simp only [Int.cast_neg,Prod.fst_add,Prod.snd_add,Complex.ofReal_add,Complex.ofReal_intCast]
    ring
  rw [term,den,H,physicalCellKernel,cellCenter]


theorem cell_positive_sum(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(q:ℝ×ℝ):
    ENNReal.ofReal (cellValue τ a b q)=∑'i:ℤ×ℤ,ENNReal.ofReal (physicalCellKernel τ a b (translation i q)):=by
  unfold cellValue sum
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i=>by unfold term;have :=den_pos τ A B (cellCenter τ q) i;positivity)
    (absolute 7 (by decide) τ A B (cellCenter τ q))]
  rw [←tileIndex.tsum_eq (fun i:Lattice=>ENNReal.ofReal (term 7 τ a b (cellCenter τ q) i))]
  simp_rw [actual_tile_term]

theorem measured_positive_mean(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b):
    (∫⁻q in unitSquare,ENNReal.ofReal (cellValue τ a b q))=ENNReal.ofReal (π/(6*b*a^6)):=by
  have I:=physical_cell_I τ A B
  have M:Measurable (physicalCellKernel τ a b):=by unfold physicalCellKernel;fun_prop
  simp_rw [cell_positive_sum τ A B]
  rw [positive_unfold (fun q=>ENNReal.ofReal (physicalCellKernel τ a b q))
    (ENNReal.measurable_ofReal.comp M)]
  rw [←ofReal_integral_eq_lintegral_ofReal I (Filter.Eventually.of_forall (physical_cell_nn τ A B)),
    physical_cell_integral τ A B]

theorem cell_integrable(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b):
    IntegrableOn (cellValue τ a b) unitSquare:=by
  refine ⟨(cell_meas τ a b).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (cell_nn τ A B)),measured_positive_mean τ A B]
  exact ENNReal.ofReal_lt_top

theorem actual_zero_mode(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b):
    (∫q in unitSquare,cellValue τ a b q)=π/(6*b*a^6):=by
  have H:=measured_positive_mean τ A B
  rw [←ofReal_integral_eq_lintegral_ofReal (cell_integrable τ A B)
    (Filter.Eventually.of_forall (cell_nn τ A B))] at H
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg_of_ae_restrict (Filter.Eventually.of_forall (cell_nn τ A B)))
    (by positivity)).mp H

#print axioms measured_positive_mean
#print axioms actual_zero_mode
end AdS5CFT4.Localization.CoulombTorus
