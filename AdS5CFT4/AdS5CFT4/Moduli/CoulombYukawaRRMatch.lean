import AdS5CFT4.Moduli.CoulombYukawaRootWinding
import AdS5CFT4.Moduli.CoulombWZLevel
/-! Equality of the independently computed actual chiral
root-pair winding and the quantized RR five-form period.
The finite-color cubic R anomaly count is separate.
A full quantum determinant phase/descent is not inferred. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding
open Real CoulombWZ AdS5CFT4.Protected.Cartan

theorem actual_winding_RR_level {gs α h C r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(flux:magneticFiveFlux gs h C r=(2*π)^4*α^2*N):
    pairWindingSum N=(angularWZLevel gs α h C r:ℂ):=by
  rw [actual_pair_count,level_integral gp ap rp N flux]
  norm_cast

theorem actual_winding_anomaly_count {N:ℕ}(hp:0<N):
    UVR N-IRR N=2*(pairWindingSum N).re*weylUnit:=by
  rw [separated_color_anomaly hp,actual_pair_count,Complex.natCast_re]

theorem readout_if_quantum_descent {gs α h C r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(hp:0<N)(flux:magneticFiveFlux gs h C r=(2*π)^4*α^2*N)
    (measured:ℝ)(descent:measured=2*(pairWindingSum N).re*weylUnit):
    UVR N=IRR N+measured ∧ measured=2*angularWZLevel gs α h C r*weylUnit:=by
  have H:=actual_winding_anomaly_count hp
  constructor
  · linarith
  · rw [descent,actual_winding_RR_level gp ap rp N flux,Complex.ofReal_re]

#print axioms actual_winding_RR_level
#print axioms actual_winding_anomaly_count
#print axioms readout_if_quantum_descent
end AdS5CFT4.Moduli.YukawaWinding
