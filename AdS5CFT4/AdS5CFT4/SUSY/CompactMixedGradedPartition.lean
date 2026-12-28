import AdS5CFT4.SUSY.CompactMixedGradedThermal
import AdS5CFT4.SUSY.CompactMixedVacuumUnique
/-! The true graded length-weighted one-loop trace equals the unique
vacuum at every rank. This is not the ordinary N=4 index, because
the weight is length rather than the full physical D0 ensemble. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency true

lemma physicalParity_vacuum(N:ℕ):physicalParity N 0=1:=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change mixedParity N (v:Mix N)=(v:Mix N)
  exact actual_parity_vacuum _ v.property.1
lemma spectralEnd_vacuum{N:ℕ}(hN:0<N)(β:ℝ)(z:ℂ):
    spectralEnd (actualLengthSpectrum N 0)
      (fun e=>Complex.exp (-((β*((0:ℕ):ℝ):ℝ):ℂ)-z*(e:ℂ)))=1:=by
  apply (actualLengthSpectrum N 0).basis.ext
  intro i
  rw [spectralEnd_basis,actual_energy_zero_length hN]
  simp

theorem actual_graded_vacuum_layer{N:ℕ}(hN:0<N)(β:ℝ)(z:ℂ):
    gradedLengthLayer N 0 β z=1:=by
  unfold gradedLengthLayer
  rw [physicalParity_vacuum,spectralEnd_vacuum hN,map_one,mul_one]
  simp [Matrix.trace_one,actual_dim0_one]

def gradedLengthPartition(N:ℕ)(β:ℝ)(z:ℂ):ℂ:=∑' l:ℕ,gradedLengthLayer N l β z

theorem actual_graded_length_partition{N:ℕ}(hN:0<N)(β:ℝ)(z:ℂ):
    gradedLengthPartition N β z=1:=by
  unfold gradedLengthPartition
  rw [tsum_eq_single 0]
  · exact actual_graded_vacuum_layer hN β z
  · intro l hl;exact actual_graded_layer_zero N l (Nat.pos_of_ne_zero hl) β z

#print axioms actual_graded_vacuum_layer
#print axioms actual_graded_length_partition
end AdS5CFT4.SUSY.CompactMixed
