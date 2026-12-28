import AdS5CFT4.Perturbative.BPSTSpinTwoResolvent
import AdS5CFT4.SUSY.StressShockDictionary

/-! # Absolute stress Ward units of the j=2 Regge anchor in the bulk chart

Compose the independently wound finite-color four-point stress block with
the normalized Regge resolvent and the chord Einstein Green. Isolate the
two external radial factors and the scalar Ward coefficient rather than
identifying the full CFT amplitude with one exchange. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.H3
open Real Filter AdS5CFT4.SUSY AdS5CFT4.Protected.Witten.ShearChord
open scoped Topology

theorem stress_bulk_chart {N:ℕ} (Npos:1<N) {z b:ℝ} (Z:0<z) (B:0<b) (x y:ℝ) (A:0<(z-b)^2+x^2+y^2):
  Tendsto (fun σ:ℝ=>(σ:ℂ)*StressRegge.second 2 2 (StressRegge.Csu N) (arcosh (chord z b x y)) σ)
    (𝓝[>] 0) (𝓝 ((32*(π:ℂ)^2*Complex.I/((N:ℂ)^2-1))*(K z b x y/(b*z):ℝ))):=by
  rw [einstein_exchange Z B x y A,mul_div_cancel_left₀ _ (mul_pos B Z).ne']
  exact StressRegge.su Npos (arcosh_pos (chord_pos Z B A))

end AdS5CFT4.Perturbative.Regge.H3
#print axioms AdS5CFT4.Perturbative.Regge.H3.stress_bulk_chart
