import AdS5CFT4.Moduli.CoulombWZCap
import AdS5CFT4.Protected.CartanAnomalyWeights

/-! Numerical comparison of the actual D3 angular five-form WZ level
with the independently counted finite-color R-symmetry Weyl anomaly
difference along SU(N+1)→SU(N)×U(1). The unit SU(4)/Sp(2) WZ descent
into the two Weyl units is a further global/topological input:
neither this equality nor cap-extension quantization proves that
descent, the general gauged WZ functional, or quantum protection. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWZ
open Real Set MeasureTheory
open scoped Interval
open D3BIon (mu3)
open Multi.Shell
open AdS5CFT4.Protected.Cartan

theorem half_angular_mass:(∫θ in (0:ℝ)..(π/2),sin θ^4)=3*π/16:=by
  have A:IntervalIntegrable (fun θ:ℝ=>sin θ^4) volume 0 (π/2):=
    (continuous_sin.pow 4).intervalIntegrable _ _
  have B:IntervalIntegrable (fun θ:ℝ=>sin θ^4) volume (π/2) π:=
    (continuous_sin.pow 4).intervalIntegrable _ _
  have E:(∫θ in (π/2)..π,sin θ^4)=∫θ in (0:ℝ)..(π/2),sin θ^4:=by
    have H:=intervalIntegral.integral_comp_sub_left (f:=fun t:ℝ=>sin t^4)
      (a:=π/2) (b:=π) π
    rw [show π-π=0 by ring,show π-π/2=π/2 by ring] at H
    simpa only [sin_pi_sub] using H
  have G:=intervalIntegral.integral_add_adjacent_intervals A B
  rw [E,angular_mass] at G
  linarith

theorem equator_extension {gs α h C r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N)(u:FiveSphere):
    northCap gs α h C r (π/2) u=π*(N:ℝ) ∧
    Complex.exp (Complex.I*(northCap gs α h C r (π/2) u:ℂ))=(-1:ℂ)^N:=by
  have E:=cap_quantized_formula gp ap rp N q (θ:=π/2)
    (by positivity) (by linarith [pi_pos]) u
  rw [half_angular_mass] at E
  have H:northCap gs α h C r (π/2) u=π*(N:ℝ):=by linarith
  refine ⟨H,?_⟩
  rw [H]
  push_cast
  rw [show Complex.I*(π*(N:ℂ))=(N:ℂ)*(π*Complex.I) by ring,Complex.exp_natCast_mul,
    Complex.exp_pi_mul_I]

def angularWZLevel(gs α h C r:ℝ):ℝ:=mu3 gs α*magneticFiveFlux gs h C r/(2*π)

theorem level_integral {gs α h C r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N):
    angularWZLevel gs α h C r=N:=by
  rw [angularWZLevel,full_extension_quantized gp ap rp N q]
  field_simp [pi_ne_zero]

def UVR (N:ℕ):ℝ:=boundaryCoefficient (Gauge.Anomaly.adjointDim (N+1))
def IRR (N:ℕ):ℝ:=boundaryCoefficient (Gauge.Anomaly.adjointDim N)+boundaryCoefficient 1

theorem separated_color_anomaly {N:ℕ}(hp:0<N):
    UVR N-IRR N=2*(N:ℝ)*weylUnit:=by
  unfold UVR IRR
  rw [actual_color (N+1) (Nat.succ_pos _),actual_color N hp]
  have E:boundaryCoefficient 1=weylUnit:=by
    unfold boundaryCoefficient
    rw [mul_assoc,independent_plane]
    norm_num
  rw [E]
  unfold weylUnit
  push_cast
  field_simp [pi_ne_zero] <;>ring

theorem level_matches_count {gs α h C r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(hp:0<N)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N):
    UVR N-IRR N=2*angularWZLevel gs α h C r*weylUnit:=by
  rw [level_integral gp ap rp N q,separated_color_anomaly hp]

/-- Explicitly separate the additional descent normalization from the
already kernel-checked WZ level and finite-color anomaly count. -/
theorem anomaly_match_if_descent {gs α h C r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(hp:0<N)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N)
    (measured:ℝ)(descent:measured=2*angularWZLevel gs α h C r*weylUnit):
    UVR N=IRR N+measured:=by
  have H:=level_matches_count gp ap rp N hp q
  linarith

#print axioms half_angular_mass
#print axioms equator_extension
#print axioms level_integral
#print axioms separated_color_anomaly
#print axioms level_matches_count
end AdS5CFT4.Moduli.CoulombWZ
