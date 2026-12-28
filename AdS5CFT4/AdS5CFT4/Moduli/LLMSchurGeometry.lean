import AdS5CFT4.Moduli.LLMFermionDroplet
import AdS5CFT4.Protected.UnitaryTraceSector

/-! Finite N, all degrees: the original measured complex-adjoint
single-scalar U(N) multitrace quotient and each occupied planar droplet
share one exact tableau label, including independent area and excitation
integrals. Sharp phase-space cells are an LLM dictionary assignment,
not exact oscillator Wigner distributions. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Filled Labels)
open AdS5CFT4.Protected.TraceSector Real MeasureTheory
def fermionBasis (N J:ℕ):Module.Basis (Filled N J) ℂ (Sector N J):=
  (schurBasis N J).reindex (fixed N J)
theorem actual_schur_droplet {δ:ℝ}(hd:0<δ){N J:ℕ}(u:Filled N J):
    fermionBasis N J u≠0 ∧
    (∫_ in occupied δ u.1,(1:ℝ))/(2*π*δ)=N ∧
    (∫z in occupied δ u.1,‖z‖^2/(2*δ))/(2*π*δ)-(N:ℝ)^2/2=J :=by
  refine ⟨(fermionBasis N J).ne_zero u,?_,?_⟩
  · rw [occupied_area hd];field_simp
  · rw [occupied_energy hd,u.2,Nat.cast_add];ring
theorem exact_occupancy_dimension (N J:ℕ):
    Module.finrank ℂ (Sector N J)=Fintype.card (Labels N J):=rank N J
#print axioms actual_schur_droplet
#print axioms fermionBasis
end AdS5CFT4.Moduli.LLM
