import AdS5CFT4.Moduli.CoulombShearScalarPair
import AdS5CFT4.Moduli.CoulombThresholdPhase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual measured angular rest-frame two-particle shear factor,
retaining the same dΩ from the verified original invariant bin. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open Real MeasureTheory
open scoped Interval

theorem polar_fifth:(∫θ in (0:ℝ)..π,sin θ^5)=16/15:=by
 rw [show (5:ℕ)=3+2 by decide,integral_sin_pow]
 rw [show (3:ℕ)=1+2 by decide,integral_sin_pow]
 norm_num [integral_sin]

theorem azimuth_fourth:(∫φ in (0:ℝ)..2*π,cos φ^2*sin φ^2)=π/4:=by
 simp_rw [mul_comm (cos _ ^ 2),integral_sin_sq_mul_cos_sq]
 rw [show 4*(2*π)=(8:ℤ)*π by norm_num;ring,Real.sin_int_mul_pi]
 simp
 ring

def intensityMean(m k:ℝ):ℝ:=(∫θ:ℝ in 0..π,∫φ:ℝ in 0..2*π,
  sin θ*Complex.normSq (shearAmp (restMomentum m k θ φ 1) (restMomentum m k θ φ (-1))))/(4*π)

theorem actual_intensity_mean(m k:ℝ):intensityMean m k=4*k^4/15:=by
 unfold intensityMean
 simp_rw [actual_shear_intensity]
 have E(θ φ:ℝ):sin θ*(4*k^4*sin θ^4*cos φ^2*sin φ^2)=
   (4*k^4*sin θ^5)*(cos φ^2*sin φ^2):=by ring
 simp_rw [E,intervalIntegral.integral_const_mul,azimuth_fourth]
 have F(θ:ℝ):4*k^4*sin θ^5*(π/4)=(π*k^4)*sin θ^5:=by ring
 simp_rw [F,intervalIntegral.integral_const_mul,polar_fifth]
 field_simp [pi_ne_zero]
 <;>ring

#print axioms polar_fifth
#print axioms azimuth_fourth
#print axioms actual_intensity_mean
end AdS5CFT4.Moduli.CoulombShear
