import AdS5CFT4.Moduli.D3InternalWilsonGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A real smooth angle chart for the connected half-string with
internal displacement. The parameter phi=asin(z/Z) removes the turning
singularity of the radial graph; it includes the deepest point phi=pi/2.
The scalar parameter a is 1 minus the squared dimensionless internal
momentum. Direct velocity jets, and exact two cyclic momenta, follow.
-/
noncomputable section
namespace AdS5CFT4.Moduli.InternalWilson
open Real MeasureTheory Set
open scoped Interval Topology

def den (a φ : ℝ) : ℝ := sqrt (1+a*sin φ^2)
def zPos (Z φ : ℝ) : ℝ := Z*sin φ
def xVel (a Z φ : ℝ) : ℝ := Z*sqrt a*sin φ^2/den a φ
def zVel (Z φ : ℝ) : ℝ := Z*cos φ
def angleVel (a φ : ℝ) : ℝ := sqrt (1-a)/den a φ

theorem den_pos {a : ℝ} (ha : 0 ≤ a) (φ : ℝ) : 0 < den a φ := by
  unfold den
  exact Real.sqrt_pos.2 (by positivity)

theorem den_sq {a : ℝ} (ha : 0 ≤ a) (φ : ℝ) :
    den a φ^2 = 1+a*sin φ^2 := by unfold den;exact Real.sq_sqrt (by positivity)

theorem continuous_den (a : ℝ) : Continuous (den a) := by unfold den;fun_prop
theorem continuous_xVel {a : ℝ} (ha : 0 ≤ a) (Z : ℝ) : Continuous (xVel a Z) := by
  unfold xVel
  exact (by fun_prop : Continuous (fun φ : ℝ ↦ Z*sqrt a*sin φ^2)).div
    (continuous_den a) (fun φ ↦ (den_pos ha φ).ne')
theorem continuous_angleVel {a : ℝ} (ha : 0 ≤ a) : Continuous (angleVel a) := by
  unfold angleVel
  exact continuous_const.div (continuous_den a) (fun φ ↦ (den_pos ha φ).ne')

def xPos (a Z φ : ℝ) : ℝ := ∫ t in (0:ℝ)..φ,xVel a Z t
def anglePos (a φ : ℝ) : ℝ := ∫ t in (0:ℝ)..φ,angleVel a t

theorem actual_x_pos {a : ℝ} (ha : 0 ≤ a) (Z φ : ℝ) :
    HasDerivAt (xPos a Z) (xVel a Z φ) φ := by
  have H := continuous_xVel ha Z
  exact intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable _ _)
    H.stronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt

theorem actual_angle_pos {a : ℝ} (ha : 0 ≤ a) (φ : ℝ) :
    HasDerivAt (anglePos a) (angleVel a φ) φ := by
  have H := continuous_angleVel ha
  exact intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable _ _)
    H.stronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt

theorem actual_z_pos (Z φ : ℝ) : HasDerivAt (zPos Z) (zVel Z φ) φ := by
  simpa [zPos,zVel] using! (hasDerivAt_sin φ).const_mul Z

theorem actual_internal_circle (B : Causal.OrthoPair) {a : ℝ} (ha : 0 ≤ a) (φ : ℝ) :
    HasDerivAt (fun s ↦ (Causal.greatCircle B 1 (anglePos a s)).val)
      (angleTangent B (anglePos a φ) (angleVel a φ)) φ :=
  actual_angle_jet B (actual_angle_pos ha φ)

/-- Original Lorentzian induced spatial speed, including BOTH the
boundary and internal velocities. Holds for the entire angle chart. -/
theorem actual_speedSq {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Z φ : ℝ) :
    speedSq (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ) =
      Z^2/den a φ^2 := by
  have dn := (den_pos ha φ).ne'
  unfold speedSq zPos xVel zVel angleVel
  simp only [div_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt (sub_nonneg.mpr ha1)]
  field_simp [dn]
  rw [den_sq ha]
  have H := sin_sq_add_cos_sq φ
  linear_combination Z^2*(1+a*sin φ^2)*H

theorem actual_speed {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z) (φ : ℝ) :
    speed (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ) = Z/den a φ := by
  unfold speed
  rw [actual_speedSq ha ha1,←div_pow,Real.sqrt_sq (div_nonneg Zp.le (den_pos ha φ).le)]

/-- The two actual momenta in the original NG action are independently
constant on this whole connected half-profile away from z=0. -/
theorem actual_x_momentum {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z)
    (L φ : ℝ) (sp : 0 < sin φ) :
    pX L (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ) = L^2*sqrt a/Z^2 := by
  unfold pX
  rw [actual_speed ha ha1 Zp]
  unfold zPos xVel
  field_simp [Zp.ne',sp.ne',(den_pos ha φ).ne'] <;> ring

theorem actual_angle_momentum {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z)
    (L φ : ℝ) :
    pTheta L (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ) = L^2*sqrt (1-a)/Z := by
  unfold pTheta
  rw [actual_speed ha ha1 Zp]
  unfold angleVel
  field_simp [Zp.ne',(den_pos ha φ).ne'] <;> ring

theorem actual_z_momentum {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z)
    (L φ : ℝ) :
    pZ L (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ) =
      L^2/Z^2*(cos φ*den a φ/sin φ^2) := by
  unfold pZ
  rw [actual_speed ha ha1 Zp]
  unfold zPos zVel
  by_cases S:sin φ=0
  · simp [S]
  · field_simp [Zp.ne',S,(den_pos ha φ).ne'] <;> ring

theorem actual_force_value {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z)
    (L φ : ℝ) (sp : 0 < sin φ) :
    zForce L (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ) =
      L^2/Z^2*((-2+(1-a)*sin φ^2)/(sin φ^3*den a φ)) := by
  unfold zForce
  rw [actual_speed ha ha1 Zp]
  unfold zPos angleVel
  rw [div_pow,Real.sq_sqrt (sub_nonneg.mpr ha1)]
  field_simp [Zp.ne',sp.ne',(den_pos ha φ).ne'] <;> ring

theorem original_profile_lag {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z)
    (L φ : ℝ) (sp : 0 < sin φ) :
    lag L (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ) =
      L^2/(Z*sin φ^2*den a φ) := by
  unfold lag
  rw [actual_speed ha ha1 Zp]
  unfold zPos
  field_simp [Zp.ne',sp.ne',(den_pos ha φ).ne'] <;> ring

#print axioms actual_x_pos
#print axioms actual_internal_circle
#print axioms actual_x_momentum
#print axioms actual_angle_momentum
#print axioms original_profile_lag
end AdS5CFT4.Moduli.InternalWilson
