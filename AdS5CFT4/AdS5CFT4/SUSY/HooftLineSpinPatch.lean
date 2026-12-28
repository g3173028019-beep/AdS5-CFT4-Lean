import AdS5CFT4.SUSY.HooftLineSpinDirac
/-! Actual half-azimuthal waves in the rotating polar spin frame.
The spin lift has the minus sign after 2π; the north/south
magnetic overlap remains the same integer gauge transition.
No global completeness assertion is required. -/
noncomputable section
open Complex Real Matrix
namespace AdS5CFT4.SUSY.HooftLine
open AdS5CFT4.SUSY.SpatialTwist
def spinWave(k:ℤ)(φ:ℝ):ℂ:=waveKK k (1/2) φ
def spinLift(φ:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
 !![Complex.exp (-I*(φ:ℂ)/2),0;0,Complex.exp (I*(φ:ℂ)/2)]
theorem polar_lift_sign(φ:ℝ):spinLift (φ+2*π)= -spinLift φ:=by
 have h(s:ℝ)(S:s=1∨s= -1):
   Complex.exp (s*I*((φ+2*π:ℝ):ℂ)/2)=
     -Complex.exp (s*I*(φ:ℂ)/2):=by
  push_cast
  rw [show (s:ℂ)*I*((φ:ℂ)+2*π)/2=(s:ℂ)*I*(φ:ℂ)/2+(s:ℂ)*(π:ℂ)*I by ring,Complex.exp_add]
  rcases S with rfl|rfl
  · simp [Complex.exp_pi_mul_I]
  · norm_num
 ext i j
 fin_cases i <;>fin_cases j
 · simpa [spinLift] using h (-1) (Or.inr rfl)
 · simp [spinLift]
 · simp [spinLift]
 · simpa [spinLift] using h 1 (Or.inl rfl)
theorem spin_period(k:ℤ)(φ:ℝ):spinWave k (φ+2*π)= -spinWave k φ:=antiperiodic k φ
theorem actual_spin_patch(p k:ℤ)(φ:ℝ):
 spinWave k φ=phase p φ*spinWave (k-p) φ:=by
 unfold spinWave waveKK
 rw [phase_read,←Complex.exp_add]
 congr 1
 push_cast;ring
theorem spin_wave_derivative(k:ℤ)(φ:ℝ):
 HasDerivAt (spinWave k) (I*((k:ℂ)+1/2)*spinWave k φ) φ:=by
 unfold spinWave
 simpa using literal_derivative k (1/2) φ
theorem actual_spin_azimuth(p k:ℤ)(u φ:ℝ):
 covφ (north p u) (spinWave k) φ=
 I*((k:ℂ)+1/2-(p:ℂ)*(u:ℂ))*spinWave k φ:=by
 rw [covφ,(spin_wave_derivative k φ).deriv,north]
 push_cast;ring
#print axioms polar_lift_sign
#print axioms spin_period
#print axioms actual_spin_patch
#print axioms actual_spin_azimuth
end AdS5CFT4.SUSY.HooftLine
