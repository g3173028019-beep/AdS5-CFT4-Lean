import AdS5CFT4.Protected.S5SpectralCumulative
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! Independent round volume and cotangent phase-space coefficient
of the measured scalar harmonic Weyl growth. For the actual round
unit S5 the ordinary real five-dimensional momentum ball and six-
dimensional spherical surface measure give Vol(S5)Vol(B5)/(2π)^5
=1/60, exactly the independently counted eigenvalue coefficient.
This identifies the effective spectral dimension in this sector,
not a uniqueness theorem for higher-dimensional geometry. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Spectral
open MeasureTheory Real Set Filter
open scoped Topology
abbrev Mom5:=EuclideanSpace ℝ (Fin 5)
def actualMomentumBall:ℝ:=(volume (Metric.ball (0:Mom5) 1)).toReal
theorem momentum_ball_volume:actualMomentumBall=8*π^2/15:=by
 unfold actualMomentumBall
 rw [InnerProductSpace.volume_ball_of_dim_odd (k:=2) (show Module.finrank ℝ Mom5=2*2+1 by simp [Mom5]) _ _]
 norm_num [Mom5,Nat.doubleFactorial,ENNReal.toReal_ofReal (by positivity:0≤π^2*2^3/15)] <;> rw [ENNReal.toReal_ofReal (by positivity)] <;>ring
theorem actual_sphere_volume:RoundFive.angular.real univ=π^3:=by
 rw [RoundFive.angular,Measure.toSphere_real_apply_univ,Measure.real,
   InnerProductSpace.volume_ball_of_dim_even (k:=3) (show Module.finrank ℝ RoundFive.T=2*3 by rw [RoundFive.dimension]) _ _]
 norm_num [RoundFive.dimension,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^3/6)] <;>ring
def geometricCoefficient:ℝ:=RoundFive.angular.real univ*actualMomentumBall/((2*π)^5)
theorem actual_Weyl_coefficient:geometricCoefficient=1/60:=by
 rw [geometricCoefficient,actual_sphere_volume,momentum_ball_volume]
 field_simp [Real.pi_ne_zero];ring
theorem true_geometric_read:
 Tendsto (fun n:ℕ=>(cumulative n:ℝ)/(mass n)^5) atTop (𝓝 geometricCoefficient):=by
 rw [actual_Weyl_coefficient];exact actual_Weyl_mass
theorem physical_radius_coefficient{L:ℝ}(hL:0<L):
 Tendsto (fun n:ℕ=>(cumulative n:ℝ)/(mass n/L)^5) atTop (𝓝 (L^5/60)):=by
 have H:∀n:ℕ,(cumulative n:ℝ)/(mass n/L)^5=L^5*((cumulative n:ℝ)/(mass n)^5):=by
   intro n
   have M:mass n≠0:=by unfold mass massSq;positivity
   field_simp [hL.ne',M]
 have T:=actual_Weyl_mass.const_mul (L^5)
 apply (tendsto_congr (fun n=>H n)).2
 change Tendsto (fun n:ℕ=>L^5*((cumulative n:ℝ)/(mass n)^5)) atTop (𝓝 (L^5*(1/60))) at T
 simpa [div_eq_mul_inv] using T
end AdS5CFT4.Protected.S5Spectral
#print axioms AdS5CFT4.Protected.S5Spectral.actual_Weyl_coefficient
#print axioms AdS5CFT4.Protected.S5Spectral.true_geometric_read
