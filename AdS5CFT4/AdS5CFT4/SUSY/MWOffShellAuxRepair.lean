import AdS5CFT4.SUSY.MWOffShellAuxReal
import AdS5CFT4.SUSY.MWOffShellActual
/-! Selected fixed-parameter auxiliary correction, in the doubled
bracket convention of MWGauginoClosure. This realizes cancellation
on the actual off-shell counterexample; no all-jets or nine-parameter
auxiliary action theorem is asserted here. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWOffShell
open IIBSpin MWFierz SchurKK ClassicalSYM MWGaugino
lemma aux_selected_d:aux 1 false=d:=by
 rw [d_read]
 simp [aux,cA,cB,auxFirst,auxSecond,auxSign,ev,auxBasis,sub_eq_add_neg]
/-- The seven other basis directions supply the selected
auxiliary correction. The (0,false) direction is epsilon and
is explicitly excluded from the sum. -/
def auxiliaryCorrection(D:Jets):V32:=
 ∑k:Fin 4,∑b:Bool,if k=0∧b=false then 0 else
 (-2*bil (aux k b) (MWGaugino.dirac D) chargeC) • aux k b
lemma auxiliary_selected_read(k:Fin 4)(b:Bool):
 bil (aux k b) (MWGaugino.dirac selectedJet) chargeC=
 if k=1∧b=false then 2 else 0:=by
 rw [actual_dirac]
 change (aux k b) ⬝ᵥ (chargeC*ᵥ (g10 timeIdx*ᵥ d))=_
 rw [Matrix.mulVec_mulVec]
 change vectorBil (aux k b) d timeIdx=_
 rw [←aux_selected_d,aux_gram,actual_translation_vector]
 simp
theorem actual_selected_auxiliary_correction:
 auxiliaryCorrection selectedJet=(-4:ℂ) • d:=by
 unfold auxiliaryCorrection
 have H(k:Fin 4)(b:Bool):
  (if k=0∧b=false then 0 else
  (-2*bil (aux k b) (MWGaugino.dirac selectedJet) chargeC) • aux k b)=
  if k=1∧b=false then (-4:ℂ) • d else 0:=by
  rw [auxiliary_selected_read]
  by_cases h:k=1∧b=false
  · rcases h with ⟨rfl,rfl⟩
    norm_num [aux_selected_d]
  · simp [h]
 simp_rw [H]
 simp only [Bool.true_eq_false, and_false, and_true, if_false, Fintype.sum_bool,add_zero]
 simp
theorem actual_selected_repaired_bracket:
 bracket e e selectedJet+auxiliaryCorrection selectedJet=
 (∑i:I10,velocity e e i • selectedJet i):=by
 rw [actual_nonzero_remainder,actual_selected_auxiliary_correction,add_assoc,←add_smul]
 norm_num
#print axioms auxiliary_selected_read
#print axioms actual_selected_auxiliary_correction
#print axioms actual_selected_repaired_bracket
end AdS5CFT4.SUSY.MWOffShell
