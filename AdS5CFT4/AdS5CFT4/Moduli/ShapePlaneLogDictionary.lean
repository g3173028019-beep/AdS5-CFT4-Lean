import AdS5CFT4.Moduli.ShapePlaneWave
import AdS5CFT4.Moduli.ShapePlaneLog
import AdS5CFT4.Moduli.ShapePlaneFlux
/-! Fourier wave in an arbitrary two-dimensional spatial direction:
the actual differentiated Cartesian solution of the finite-cutoff
RT Jacobi equation has both a power divergence and universal local
logarithm. The coefficient is the mixed Hessian (the quadratic
Taylor coefficient is half). No HRT dominance or nonlinear curved
boundary extension is claimed here. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Filter Set MeasureTheory AdS5CFT4.Gauge.ShearPlane
open scoped Topology
theorem wave_cont(a b:ℝ):Continuous (wave a b):=by unfold wave;fun_prop
theorem wave_bound(a b:ℝ)(p:ℝ×ℝ):|wave a b p|≤1:=abs_cos_le_one _
theorem true_wave_log(a b:ℝ):
    Tendsto (fun z=>(deriv (extend0 (wave a b)) z/z^3+(a^2+b^2)/(2*z^2))/(-log z))
      (𝓝[>] 0) (𝓝 ((a^2+b^2)^2/4)):=by
  obtain ⟨C,c⟩:=wave_angular_jet a b
  have w:=radial_universal (meanCircle (wave a b)) (circle_meas _ (wave_cont a b))
    1 (-(a^2+b^2)/4) ((a^2+b^2)^2/64) 1 C (circle_bound _ _ (wave_bound a b)) c
  have e:16*((a^2+b^2)^2/64)=(a^2+b^2)^2/4:=by ring
  rw [e] at w
  apply w.congr';filter_upwards [self_mem_nhdsWithin] with z (zp:0<z)
  rw [actual_differentiation zp _ (wave_cont a b) 1 (wave_bound a b),
    original_shell zp _ (wave_cont a b) 1 (wave_bound a b)]
  unfold sphereRead;ring
def outwardWave(L G a b z:ℝ):ℝ:=-factor L G z*deriv (extend0 (wave a b)) z
theorem outward_log {G:ℝ}(gn:G≠0)(L a b:ℝ):
    Tendsto (fun z=>(outwardWave L G a b z-L^3*(a^2+b^2)/(8*G*z^2))/(-log z))
      (𝓝[>] 0) (𝓝 (-L^3*(a^2+b^2)^2/(16*G))):=by
  have w:=(true_wave_log a b).const_mul (-L^3/(4*G))
  have e:-L^3/(4*G)*((a^2+b^2)^2/4)= -L^3*(a^2+b^2)^2/(16*G):=by ring
  rw [e] at w
  apply w.congr';filter_upwards [self_mem_nhdsWithin] with z (zp:0<z)
  unfold outwardWave factor;ring
theorem c_shape_log {G:ℝ}(gn:G≠0)(L a b c:ℝ)
    (independent_anomaly:c=π*L^3/(8*G)):
    Tendsto (fun z=>(outwardWave L G a b z-L^3*(a^2+b^2)/(8*G*z^2))/(-log z))
      (𝓝[>] 0) (𝓝 (-c*(a^2+b^2)^2/(2*π))):=by
  rw [independent_anomaly];convert outward_log gn L a b using 2
  field_simp [pi_ne_zero,gn] <;>ring
#print axioms true_wave_log
#print axioms outward_log
#print axioms c_shape_log
end AdS5CFT4.Moduli.Shape
