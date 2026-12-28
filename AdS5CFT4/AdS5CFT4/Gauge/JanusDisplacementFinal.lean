import AdS5CFT4.Gauge.JanusDisplacementSubtraction
import AdS5CFT4.Gauge.JanusDisplacementBulkKernel
/-! Physical normal projection with local contact polynomial removed.
The three subtraction coefficients at s0 are genuine Taylor jets;
the arbitrary RG scale μ disappears before integrating k. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusDisplacement
open Real MeasureTheory
def scaledWork(C μ s k u:ℝ):ℝ:=
  (-π^2*C/192)*(work s k u-(k^2+u)^2*log (μ^2)-(s-u)*(2*(k^2+u)*log (μ^2))-(s-u)^2*log (μ^2))
theorem scale_contact_cancel(C μ s0 s k:ℝ):
    scaledWork C μ s k s-scaledWork C μ s k s0=(-π^2*C/192)*remainder s0 s k:=by
  unfold scaledWork remainder
  ring
theorem physical_projected_response {s0 s:ℝ}(h0:0<s0)(hs:s0≤s)(C μ:ℝ):
    (∫k:ℝ,(scaledWork C μ s k s-scaledWork C μ s k s0)/(2*π))=
      -π^2*C/192*(rootKernel s-rootKernel s0-(s-s0)*rootD s0-(s-s0)^2/2*rootDD s0):=by
  simp_rw [scale_contact_cancel]
  have A:(fun k:ℝ=>(-π^2*C/192)*remainder s0 s k/(2*π))=
    fun k=>(-π^2*C/192)*(remainder s0 s k/(2*π)):=by funext k;ring
  rw [A,integral_const_mul,(actual_subtracted_projection h0 hs).2]
  unfold rootWork
  ring
theorem physical_nonlocal_read(C s:ℝ):(-π^2*C/192)*rootKernel s=boundary3 C s:=by
  unfold rootKernel boundary3;ring
theorem planar_dilaton_defect_read (N:ℕ)(φ s:ℝ):
    boundary3 (3*(N:ℝ)^2*φ^2/π^4) s= -(N:ℝ)^2*φ^2*s^2*sqrt s/(120*π^2):=by
  unfold boundary3
  field_simp [pi_ne_zero] <;>ring
#print axioms physical_projected_response
#print axioms planar_dilaton_defect_read
end AdS5CFT4.Gauge.JanusDisplacement
