import AdS5CFT4.Gauge.LightconeSmallSource
import AdS5CFT4.Gauge.LightconePhoton
/-! Independent hydrodynamic cross-check of the full lightlike spectrum.
The genuine w→0 source convergence (uniform geometric bound) and
actual flux reproduce four times the independently derived homogeneous
DC conductivity upon summing the two physical transverse polarizations.
No small-momentum assumption in the exact lightlike spectrum itself. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open Real Complex Filter Set AdS5CFT4.Gauge.RCurrent
open AdS5CFT4.Moduli.Black
open scoped Topology

theorem lightlike_conductivity_limit {L H g2:ℝ}(lp:0<L)(hp:0<H)(gp:0<g2):
    Tendsto (fun w=>traceSpectral L H g2 w/frequency L H w) (𝓝[>] (0:ℝ))
      (𝓝 (4*sigmaDC L H g2)):=by
  have N:=Complex.continuous_normSq.continuousAt.tendsto.comp source_small_limit
  have E:Continuous (fun w:ℝ=>Real.exp (-w*Real.log 2)):=by fun_prop
  have A:Tendsto (fun w:ℝ=>Real.exp (-w*Real.log 2)) (𝓝[>] 0) (𝓝 1):=by
    simpa using (E.tendsto 0).mono_left nhdsWithin_le_nhds
  have B:Complex.normSq 1≠0:=by simp
  have T:=((A.const_mul (4*sigmaDC L H g2)).div N B)
  apply (show Tendsto (fun w=>4*sigmaDC L H g2*Real.exp (-w*Real.log 2)/Complex.normSq (source w))
        (𝓝[>] 0) (𝓝 (4*sigmaDC L H g2)) by
      simp only [Function.comp_def,Complex.normSq_one,div_one,mul_one] at T
      convert T using 1 <;>funext w <;>rfl).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have wp:0<w:=hw
  rw [true_lightlike_trace wp,←source_value]
  unfold sigmaDC radialScale frequency
  field_simp [lp.ne',hp.ne',gp.ne',wp.ne'] <;>ring

#print axioms lightlike_conductivity_limit
end AdS5CFT4.Gauge.Lightcone
