import AdS5CFT4.Localization.SymmetricOccupationWeyl
import AdS5CFT4.Localization.SymmetricCenter
/-! Actual all-charge centered symmetric Wilson source readout: the
positive Gaussian center is removed from the original Weyl measure,
not guessed from the shifted test's individual signed terms. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.SymmetricOccupationFactorial
open SymmetricCharacter
theorem actual_SU_character {N:ℕ}(h:0<N)(k:ℕ)(t:ℝ):
    wilsonSym N k t =
      exp (-(k*t)^2/(2*N))*
      (∑r:Fin N→Fin (k+1),(coefficient k (fun i↦(r i).val):ℝ)*
        (∑j:(i:Fin N)→Fin ((r i).val+1),
          incWeight (fun i↦(r i).val) j*
            sourceIntegral (incSource (fun i↦(r i).val) t j)))/(partition N*(dim N k:ℝ)):=by
  rw [wilsonSym,character_center h,exact_measured_character N k t]
  simp_rw [true_shift_measure]
  ring
#print axioms actual_SU_character
end AdS5CFT4.Localization.SymmetricOccupationFactorial
