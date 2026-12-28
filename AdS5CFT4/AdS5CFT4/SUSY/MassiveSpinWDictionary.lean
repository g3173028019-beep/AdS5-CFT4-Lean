import AdS5CFT4.SUSY.MassiveSpinCharacters
import AdS5CFT4.Moduli.CoulombVectorPolarizations
import AdS5CFT4.Moduli.CoulombFermionRestCount
/-! Match independently derived actual Higgs vector, transverse
scalar and Yukawa-Weyl equation polarization counts against the
measured half-BPS little-group exterior weights. The compact
SU(2) irreducible weight rule is as in CompactCharacter, not an
assumption of the final spin multiplicities. Charged root
conjugates are not counted as extra independent multiplets. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open AdS5CFT4.Moduli
open AdS5CFT4.Moduli.ScalarPhoton
open AdS5CFT4.Moduli.CoulombFermion
theorem polarization_dictionary(D₀:CompactCharacter false)(D₁:CompactCharacter true)
 {d:RealSix}(hd:d≠0){m:ℝ}(hp:0<m)(hm:m^2=massSq d)
 {p:V4}(mass:mdot p p= -m^2):
 D₀.multiplicity 0=Module.finrank ℂ (LinearMap.ker (longitudinalMap d))∧
 3*D₀.multiplicity 2=Module.finrank ℝ (polarizationSpace p)∧
 2*D₁.multiplicity 1=Module.finrank ℂ (restPlus m d)∧
 D₀.multiplicity 1=0∧D₁.multiplicity 0=0∧D₁.multiplicity 2=0:=by
 obtain ⟨E0,E1,E2,_⟩:=even_spin_labels D₀
 obtain ⟨O0,O1,O2,_⟩:=odd_spin_labels D₁
 refine ⟨?_,?_,?_,E1,O0,O2⟩
 · rw [E0,transverse_five hd]
 · rw [E2,actual_three_polarizations hp mass]
 · rw [O1,actual_rest_spin_eight hp hm]
#print axioms polarization_dictionary
end AdS5CFT4.SUSY.MassiveRest
