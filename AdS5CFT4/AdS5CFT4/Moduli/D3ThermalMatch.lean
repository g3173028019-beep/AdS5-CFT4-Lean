import AdS5CFT4.Moduli.D3BlackThermal
import AdS5CFT4.Moduli.D3ThermalGas

/-! Compare genuinely different coupling regimes. No equality of the
thermal state of interacting SYM with a free gas is asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.Black
open Filter Set
open scoped Topology

/-- The same boundary temperature is fixed by absence of a Euclidean
conical defect, not assigned by hand while comparing the two entropies. -/
theorem actual_thermal_three_quarters {gs α L G10 G5 H r T : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hH : 0<H) (hr : 0<r) (hT : 0<T) (N : ℕ)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*Real.pi)^4*α^2*N)
    (iib : 16*Real.pi*G10 = (2*Real.pi)^7*gs^2*α^4)
    (reduced : EHZeroModeMatches L G10 G5)
    (smoothTip : Tendsto (fun s ↦ circumference L H T⁻¹ s/properRadius L H s)
      (𝓝[>] 0) (𝓝 (2*Real.pi))) :
    horizonEntropy L H G5 = (3/4)*Gas.freeEntropy ((N:ℝ)^2) T := by
  have β := (no_cone_iff_period hL hH T⁻¹).mp smoothTip
  have temp : T = hawkingT L H := by
    unfold hawkingT
    apply inv_injective
    simpa [inv_div] using β
  rw [D3_horizon_entropy hg hα hL h10 h5 hH hr N quantized iib reduced,
    Gas.free_entropy hT,← temp]
  ring

/-- Against the actual finite-rank free SU(N) gas the classical N²
coefficient alone is *not* exactly 3/4. The distinction is the one
color-singlet multiplet; no bulk N⁰ loop is predicted by this proof. -/
theorem SU_free_difference {N : ℕ} {T : ℝ} (hT : 0<T) :
    Gas.freeEntropy ((N:ℝ)^2) T - Gas.freeEntropy ((N:ℝ)^2-1) T =
      Gas.freeEntropy 1 T := by
  simp only [Gas.free_entropy hT]
  ring

#print axioms actual_thermal_three_quarters
end AdS5CFT4.Moduli.Black
