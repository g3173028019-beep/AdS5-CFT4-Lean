import AdS5CFT4.Gauge.HYEinsteinHessianContraction
import AdS5CFT4.Gauge.HYEinsteinInverseContraction
import AdS5CFT4.Gauge.HYEinsteinTraceContraction
import AdS5CFT4.Gauge.HYEinsteinSquareContraction
import AdS5CFT4.Gauge.HYProbeBasis
/-! # Reconstructed stationary original Einstein xy row
Independent physical shear/vorticity probes are obtained by actual
five-dimensional Ricci contraction before applying the first-order ODE.
The metric has zero xy source at rest; its trace-free Ricci row is the
nonlinear inhomogeneous source for the genuine second-gradient response.
-/
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
open Row
theorem actual_xy {r:ℝ} (hr:0<r) (F D E z:ℝ):
    -2*r*ricXY (atR r F D E) z =
      probe z (3*r^2*F+(1-r^4)*r*D^2-r) (2*r+6*r^2*F+4*r^3*D) (-4/r^3-4*r):=by
  unfold ricXY;rw [hessian_contraction hr.ne',inverse_contraction hr.ne',trace_contraction hr.ne',square_contraction hr.ne']
  simp only [probe,strength];field_simp [hr.ne'] <;>ring
theorem identification {r:ℝ} (h:0<r) (z:ℝ):
    -2*r*ricXY (atR r (FluidGravity.F r) (FluidGravity.D r) 0) z =
    probe z (J shear2 r) (J mixed r) (J vortex2 r):=actual_xy h _ _ _ _
#print axioms actual_xy
#print axioms identification
end AdS5CFT4.Gauge.FluidGravity.EJ

