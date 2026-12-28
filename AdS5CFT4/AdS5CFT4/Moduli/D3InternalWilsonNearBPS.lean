import AdS5CFT4.Moduli.D3InternalWilsonBPS

/-! Keep the boundary separation fixed while the internal great-circle
angle becomes antipodal. The actual subtracted connected saddle gives
a nonanalytic 3/2 law in the angular departure and vanishing force
in this stated classical limit. This is not an exact all-coupling
identification of the Wilson-loop path integral or a claim about all
connected/disconnected saddles. -/
noncomputable section
namespace AdS5CFT4.Moduli.InternalWilson
open Real Set Filter
open scoped Topology

def departureRate (a : ℝ) : ℝ := (Real.pi-internalAngle a)/a

theorem angle_limit : Tendsto internalAngle (𝓝[>] 0) (𝓝 Real.pi) := by
  have A : Tendsto departureRate (𝓝[>] 0) (𝓝 (3*Real.pi/4)) := partial_angle_limit
  have B : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have Cpi : Tendsto (fun _ : ℝ ↦ Real.pi) (𝓝[>] 0) (𝓝 Real.pi) := tendsto_const_nhds
  have T := Cpi.sub (B.mul A)
  have E : Real.pi-0*(3*Real.pi/4)=Real.pi := by ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha:0<a)
  unfold departureRate
  field_simp [ha.ne'] <;>ring

theorem energy_zero {d : ℝ} (dp : 0 < d) (L α : ℝ) :
    Tendsto (fun a ↦ renEnergy a (chosenDepth a d) L α) (𝓝[>] 0) (𝓝 0) := by
  have A : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have H := ((A.mul A.sqrt).mul (I2_limit.pow 2)).const_mul (-4*stringTension α*L^2/d)
  have E : (-4*stringTension α*L^2/d)*(0*sqrt 0*(Real.pi/4)^2)=0 := by ring
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha:0<a)
  rw [energy_fixed ha dp L α];ring

/-- True energy scaling with the physical measured internal angle.
The denominator is δθ sqrt δθ, i.e. the positive real 3/2 power. -/
theorem energy_angular_three_halves {d : ℝ} (dp : 0 < d) (L α : ℝ) :
    Tendsto (fun a ↦ renEnergy a (chosenDepth a d) L α/
      ((Real.pi-internalAngle a)*sqrt (Real.pi-internalAngle a)))
    (𝓝[>] 0) (𝓝 ((-4*stringTension α*L^2/d)*(Real.pi/4)^2/
      ((3*Real.pi/4)*sqrt (3*Real.pi/4)))) := by
  have A : Tendsto departureRate (𝓝[>] 0) (𝓝 (3*Real.pi/4)) := partial_angle_limit
  have P : 0 < 3*Real.pi/4 := by positivity
  have H := ((I2_limit.pow 2).const_mul (-4*stringTension α*L^2/d)).div
    (A.mul A.sqrt) (mul_pos P (Real.sqrt_pos.2 P)).ne'
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,A.eventually_const_lt P] with a (ha:0<a) (R:0<departureRate a)
  have E : Real.pi-internalAngle a=a*departureRate a := by
    unfold departureRate
    field_simp [ha.ne']
  change (-4*stringTension α*L^2/d*I2 a^2)/(departureRate a*sqrt (departureRate a)) = _
  rw [energy_fixed ha dp L α,E,Real.sqrt_mul ha.le]
  field_simp [ha.ne',(Real.sqrt_pos.2 ha).ne',R.ne',(Real.sqrt_pos.2 R).ne'] <;>ring

def readoutForce (a d L α : ℝ) : ℝ :=
  -4*stringTension α*L^2/d^2*(a*sqrt a)*I2 a^2

/-- The actual derivative with respect to physical separation at fixed
internal-angle parameter (hence fixed internal angle), not a separately
postulated force relation. -/
theorem actual_distance_force {a d : ℝ} (ha : 0 < a) (dp : 0 < d) (L α : ℝ) :
    HasDerivAt (fun s ↦ renEnergy a (chosenDepth a s) L α) (-readoutForce a d L α) d := by
  let C := -4*stringTension α*L^2*(a*sqrt a)*I2 a^2
  have D := (hasDerivAt_const d C).div (hasDerivAt_id d) dp.ne'
  have E : (0*d-C*1)/d^2 = -readoutForce a d L α := by
    unfold readoutForce C
    ring
  change HasDerivAt (fun s : ℝ ↦ C/s) ((0*d-C*1)/d^2) d at D
  rw [E] at D
  apply D.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds dp] with s hs
  rw [energy_fixed ha hs L α]
  unfold C
  ring

theorem distance_force_zero {d : ℝ} (dp : 0 < d) (L α : ℝ) :
    Tendsto (fun a ↦ readoutForce a d L α) (𝓝[>] 0) (𝓝 0) := by
  have A : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have H := ((A.mul A.sqrt).mul (I2_limit.pow 2)).const_mul (-4*stringTension α*L^2/d^2)
  simpa [readoutForce,Real.sqrt_zero,mul_assoc] using H

#print axioms angle_limit
#print axioms energy_zero
#print axioms energy_angular_three_halves
#print axioms actual_distance_force
#print axioms distance_force_zero
end AdS5CFT4.Moduli.InternalWilson
