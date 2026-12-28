import AdS5CFT4.SUSY.PPWaveKSEGeneralMass
/-! The homogeneous constant symmetric plane-wave family:
the actual common supercurvature kernel on physical
complexified MW seeds is 32 real iff maximal mass, and
otherwise exactly the 16-real Γ_+ kernel. This is a
statement about this source family, not arbitrary pp-waves. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators
def curbLin(lam:ℝ)(B:Matrix Trans Trans ℝ)(j:Trans):V16→ₗ[ℝ]V32:=
 ((genCurv lam B 0 j).mulVecLin.restrictScalars ℝ).comp complexSeed
def integrable(lam:ℝ)(B:Matrix Trans Trans ℝ):Submodule ℝ V16:=⨅j:Trans,LinearMap.ker (curbLin lam B j)
lemma mem_integrable(lam:ℝ)(B:Matrix Trans Trans ℝ)(v:V16):
 v∈integrable lam B↔∀j,(genCurv lam B 0 j)*ᵥ left v=0:=by
 simp [integrable,Submodule.mem_iInf,LinearMap.mem_ker,curbLin,complexSeed]
lemma row_exists(lam:ℝ)(B:Matrix Trans Trans ℝ)(h:B≠maximalMass lam):
 ∃j,row lam B j≠0:=by
 by_contra! E
 exact h ((all_rows_zero_iff lam B).mp E)
lemma zero_row(lam:ℝ)(B:Matrix Trans Trans ℝ)(j:Trans)(E:row lam B j=0):
 genCurv lam B 0 j=0:=by
 rw [genCurv_actual,E]
 simp [trSlash]
theorem max_integrable(lam:ℝ):integrable lam (maximalMass lam)=⊤:=by
 ext v
 simp only [mem_integrable,Submodule.mem_top,iff_true]
 intro j
 rw [zero_row lam _ j ((all_rows_zero_iff lam _).mpr rfl j),Matrix.zero_mulVec]
theorem generic_integrable(lam:ℝ)(B:Matrix Trans Trans ℝ)(hn:B≠maximalMass lam):
 integrable lam B=nullFull:=by
 obtain ⟨j,hj⟩:=row_exists lam B hn
 ext v
 rw [mem_integrable,nullFull_iff]
 constructor
 · intro H
   have E:=H j
   rw [genCurv_actual] at E
   exact (nonzero_curv_row _ hj _).mp E
 · intro H i
   by_cases E:row lam B i=0
   · rw [zero_row lam _ _ E,Matrix.zero_mulVec]
   · rw [genCurv_actual]
     exact (nonzero_curv_row _ E _).mpr H
theorem generic_real_count(lam:ℝ)(B:Matrix Trans Trans ℝ)(hn:B≠maximalMass lam):
 Module.finrank ℝ (integrable lam B)=16:=by rw [generic_integrable lam B hn,nullFull_dim]
theorem max_real_count(lam:ℝ):Module.finrank ℝ (integrable lam (maximalMass lam))=32:=by
 rw [max_integrable,finrank_top,real_initial_dim]
theorem full_32_iff(lam:ℝ)(B:Matrix Trans Trans ℝ):
 Module.finrank ℝ (integrable lam B)=32↔B=maximalMass lam:=by
 constructor
 · intro E
   by_contra H
   rw [generic_real_count lam B H] at E
   contradiction
 · rintro rfl;exact max_real_count lam
#print axioms generic_integrable
#print axioms generic_real_count
#print axioms full_32_iff
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
