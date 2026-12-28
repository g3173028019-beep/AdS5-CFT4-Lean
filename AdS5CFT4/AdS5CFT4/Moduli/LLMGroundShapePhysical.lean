import AdS5CFT4.Moduli.LLMGroundShapeEnergy
/-! Bind classical arbitrary-shape minimization to the independently
measured LLM fermion cell area and original occupied Young-state
energy. No assumption that arbitrary shapes are quantum states. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.GroundShape
open Real Set Metric MeasureTheory AdS4CFT3.D4FluxHalfBPSFermiSea

theorem cell_area_exact {δ:ℝ}(hd:0<δ)(N:ℕ):
    volume (ball (0:ℂ) (edge δ N))=ENNReal.ofReal (2*π*δ*N):=by
  rw [Complex.volume_ball,←ENNReal.ofReal_pow (show 0≤edge δ N from sqrt_nonneg _),edge_sq hd,
    ENNReal.coe_nnreal_eq NNReal.pi,NNReal.coe_real_pi,←ENNReal.ofReal_mul (by positivity)]
  congr 1;ring

theorem true_ground_shape {D:Set ℂ}(dm:MeasurableSet D)(m:IntegrableOn (fun p:ℂ=>‖p‖^2) D)
    {δ:ℝ}(hd:0<δ)(N:ℕ)(area:volume D=ENNReal.ofReal (2*π*δ*N)):
    0≤excitation D δ N ∧ (excitation D δ N=0↔∀ᵐ p:ℂ ∂volume,(p∈D ↔ p∈occupied δ (ground N))):=by
  rw [←cell_area_exact hd N] at area
  rw [ground_disk hd]
  exact ground_excitation D dm m hd N area

theorem measured_occupied_excitation {δ:ℝ}(hd:0<δ){N:ℕ}(u:Occupation N):
    excitation (occupied δ u) δ N=(momentum u:ℝ)-(staircase N:ℝ):=by
  have H:=occupied_energy hd u
  rw [integral_div] at H
  unfold excitation moment
  convert H using 1 <;>ring

#print axioms cell_area_exact
#print axioms true_ground_shape
#print axioms measured_occupied_excitation
end AdS5CFT4.Moduli.LLM.GroundShape
