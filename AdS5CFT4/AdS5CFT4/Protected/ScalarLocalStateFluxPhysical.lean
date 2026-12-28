import AdS5CFT4.Protected.ScalarLocalStateFluxIntegral
import AdS5CFT4.Gauge.FreeThermalVacuumSpectral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
namespace AdS5CFT4.Protected.LocalStateDetector
open Real Filter MeasureTheory
open scoped Topology
lemma measured_kernel_mass:(∫u:ℝ,unitKernel u)=3*π/8:=by
 simpa [unitKernel,AdS5CFT4.Gauge.FreeThermal.radialWeight,one_div] using AdS5CFT4.Gauge.FreeThermal.weight3_mass
theorem physical_light_ray(Δ:ℝ){e:ℝ}(he:0<e):
 Tendsto (fluxRead Δ e) atTop (𝓝 (Δ/(4*π*e))) :=
 actual_flux_limit Δ he measured_kernel_mass
theorem physical_energy_match(Δ:ℝ){e:ℝ}(he:0<e):
 Tendsto (fun r:ℝ=>4*π*fluxRead Δ e r) atTop (𝓝 (sourceEnergy Δ e)) :=
 actual_energy_match Δ he measured_kernel_mass
#print axioms physical_light_ray
#print axioms physical_energy_match
end AdS5CFT4.Protected.LocalStateDetector
