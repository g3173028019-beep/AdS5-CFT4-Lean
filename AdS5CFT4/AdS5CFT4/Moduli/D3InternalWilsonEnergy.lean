import AdS5CFT4.Moduli.D3InternalWilsonEL

/-! Exact mass subtraction for the true connected saddle. The angular
chart makes both finite shape integrals regular through the turning
point and a total-derivative identity removes the actual UV pole.
The subtraction is two straight strings ending at the same cutoff
z=Z sin(delta), extending to the Poincare horizon. -/
noncomputable section
namespace AdS5CFT4.Moduli.InternalWilson
open Real MeasureTheory Set Filter
open scoped Interval Topology

def I0 (a : ℝ) : ℝ := ∫ φ in (0:ℝ)..(Real.pi/2), (den a φ)⁻¹
def I2 (a : ℝ) : ℝ := ∫ φ in (0:ℝ)..(Real.pi/2), sin φ^2/den a φ

def separation (a Z : ℝ) : ℝ := 2*xPos a Z (Real.pi/2)
def internalAngle (a : ℝ) : ℝ := 2*anglePos a (Real.pi/2)

theorem separation_eq (a Z : ℝ) : separation a Z = 2*Z*sqrt a*I2 a := by
  unfold separation xPos xVel I2
  rw [show (fun t ↦ Z*sqrt a*sin t^2/den a t) =
      fun t ↦ (Z*sqrt a)*(sin t^2/den a t) by funext t;ring,
    intervalIntegral.integral_const_mul]
  ring

theorem internalAngle_eq (a : ℝ) : internalAngle a = 2*sqrt (1-a)*I0 a := by
  unfold internalAngle anglePos angleVel I0
  rw [show (fun t ↦ sqrt (1-a)/den a t) =
      fun t ↦ sqrt (1-a)*(den a t)⁻¹ by funext t;ring,
    intervalIntegral.integral_const_mul]
  ring

def angularPrimitive (a φ : ℝ) : ℝ := cos φ*den a φ/sin φ

theorem angularPrimitive_jet {a : ℝ} (ha : 0 ≤ a) (φ : ℝ) (sp : 0 < sin φ) :
    HasDerivAt (angularPrimitive a)
      (-(sin φ^2*den a φ)⁻¹-a*(sin φ^2/den a φ)) φ := by
  have H := ((hasDerivAt_cos φ).mul (den_jet ha φ)).div (hasDerivAt_sin φ) sp.ne'
  apply H.congr_deriv
  simp only [Pi.mul_apply]
  have D := den_sq ha φ
  have dn := (den_pos ha φ).ne'
  field_simp [sp.ne',dn]
  rw [D]
  linear_combination -(sin_sq_add_cos_sq φ)

theorem continuous_shape (a : ℝ) (ha : 0 ≤ a) :
    Continuous (fun t : ℝ ↦ sin t^2/den a t) :=
  (by fun_prop : Continuous (fun t : ℝ ↦ sin t^2)).div
    (continuous_den a) (fun t ↦ (den_pos ha t).ne')

theorem integral_identity {a δ : ℝ} (ha : 0 ≤ a) (dp : 0 < δ) (dh : δ ≤ Real.pi/2) :
    (∫ φ in δ..(Real.pi/2), (sin φ^2*den a φ)⁻¹) =
      angularPrimitive a δ-a*(∫ φ in δ..(Real.pi/2),sin φ^2/den a φ) := by
  have pos : ∀ t ∈ Icc δ (Real.pi/2),0 < sin t := by
    intro t ht
    exact sin_pos_of_pos_of_lt_pi (dp.trans_le ht.1) (ht.2.trans_lt (by linarith [Real.pi_pos]))
  have CU : ContinuousOn (angularPrimitive a) (Icc δ (Real.pi/2)) := by
    unfold angularPrimitive
    exact (continuous_cos.mul (continuous_den a)).continuousOn.div
      continuous_sin.continuousOn (fun t ht ↦ (pos t ht).ne')
  have Cw : ContinuousOn (fun t : ℝ ↦ (sin t^2*den a t)⁻¹) (Icc δ (Real.pi/2)) := by
    apply ContinuousOn.inv₀
    · exact ((continuous_sin.pow 2).mul (continuous_den a)).continuousOn
    · intro t ht;exact mul_ne_zero (pow_ne_zero 2 (pos t ht).ne') (den_pos ha t).ne'
  have C₂ := (continuous_shape a ha).continuousOn (s:=Icc δ (Real.pi/2))
  have Wi : IntervalIntegrable (fun t : ℝ ↦ (sin t^2*den a t)⁻¹) volume δ (Real.pi/2) :=
    Cw.intervalIntegrable_of_Icc dh
  have Vi : IntervalIntegrable (fun t : ℝ ↦ a*(sin t^2/den a t)) volume δ (Real.pi/2) :=
    (C₂.const_mul a).intervalIntegrable_of_Icc dh
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le dh CU
    (fun t ht ↦ angularPrimitive_jet ha t (pos t ⟨ht.1.le,ht.2.le⟩)) (Wi.neg.sub Vi)
  have A:=intervalIntegral.integral_sub Wi.neg Vi
  simp only [Pi.neg_apply,Pi.sub_apply] at A
  rw [A,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at H
  have Z : angularPrimitive a (Real.pi/2)=0 := by simp [angularPrimitive]
  rw [Z] at H
  linarith

/-- Original physical connected half string mass-subtracted at fixed
radial cutoff z=Z sin(delta), doubled for both sides. -/
def cutoffEnergy (a Z L α δ : ℝ) : ℝ :=
  2*stringTension α*((∫ φ in δ..(Real.pi/2),
    lag L (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ)) - L^2/(Z*sin δ))

theorem cutoff_energy_exact {a Z δ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (Zp : 0 < Z) (dp : 0 < δ) (dh : δ ≤ Real.pi/2) (L α : ℝ) :
    cutoffEnergy a Z L α δ =
      (2*stringTension α*L^2/Z)*
        (angularPrimitive a δ-(sin δ)⁻¹-
          a*(∫ φ in δ..(Real.pi/2),sin φ^2/den a φ)) := by
  unfold cutoffEnergy
  have H : (∫ φ in δ..(Real.pi/2),
    lag L (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ)) =
      ∫ φ in δ..(Real.pi/2),(L^2/Z)*(sin φ^2*den a φ)⁻¹ := by
    apply intervalIntegral.integral_congr_Ioo_of_le dh
    intro t ht
    have sp := sin_pos_of_pos_of_lt_pi (dp.trans ht.1) (ht.2.trans (by linarith [Real.pi_pos]))
    change lag L (zPos Z t) (xVel a Z t) (zVel Z t) (angleVel a t) = _
    rw [original_profile_lag ha ha1 Zp L t sp]
    ring
  rw [H,intervalIntegral.integral_const_mul,integral_identity ha dp dh]
  ring

theorem primitive_cancellation {a δ : ℝ} (ha : 0 ≤ a) (dp : 0 < δ) (dh : δ < Real.pi/2) :
    angularPrimitive a δ-(sin δ)⁻¹ =
      ((a-1)*sin δ-a*sin δ^3)/(cos δ*den a δ+1) := by
  have sp := sin_pos_of_pos_of_lt_pi dp (dh.trans (by linarith [Real.pi_pos]))
  have cp := cos_pos_of_mem_Ioo (show δ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],dh⟩)
  have dn : 0 < cos δ*den a δ+1 := add_pos (mul_pos cp (den_pos ha δ)) zero_lt_one
  unfold angularPrimitive
  field_simp [sp.ne',dn.ne']
  calc
    _ = cos δ^2*den a δ^2-1 := by ring
    _ = _ := by rw [den_sq ha];linear_combination (1+a*sin δ^2)*(sin_sq_add_cos_sq δ)

theorem primitive_UV {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun δ ↦ angularPrimitive a δ-(sin δ)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have N : Continuous (fun δ : ℝ ↦ (a-1)*sin δ-a*sin δ^3) := by fun_prop
  have Q : Continuous (fun δ : ℝ ↦ cos δ*den a δ+1) :=
    (continuous_cos.mul (continuous_den a)).add continuous_const
  have Qn : cos (0:ℝ)*den a 0+1≠0 := by norm_num [den]
  have C := N.continuousAt.div Q.continuousAt Qn
  have L : Tendsto (fun δ : ℝ ↦ ((a-1)*sin δ-a*sin δ^3)/(cos δ*den a δ+1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [den,Pi.div_apply] using! C.tendsto.mono_left nhdsWithin_le_nhds
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0 < Real.pi/2 by positivity)] with δ h
  exact (primitive_cancellation ha h.1 h.2).symm

theorem shape_integral_UV {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun δ : ℝ ↦ ∫ φ in δ..(Real.pi/2),sin φ^2/den a φ)
      (𝓝[>] 0) (𝓝 (I2 a)) := by
  have H := continuous_shape a ha
  have C := intervalIntegral.continuous_primitive (μ:=volume) (fun a b ↦ H.intervalIntegrable a b) (Real.pi/2)
  have E : (fun δ : ℝ ↦ ∫ φ in δ..(Real.pi/2),sin φ^2/den a φ) =
      fun δ : ℝ ↦ -(∫ φ in (Real.pi/2)..δ,sin φ^2/den a φ) := by
    funext δ;rw [intervalIntegral.integral_symm]
  have C' : Continuous (fun δ : ℝ ↦ ∫ φ in δ..(Real.pi/2),sin φ^2/den a φ) := by
    rw [E]
    simpa only [Pi.neg_apply] using! C.neg
  exact C'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Finite interaction energy after the actual common-cutoff two-string
mass subtraction; no ad hoc subtraction of an angular-dependent pole. -/
def renEnergy (a Z L α : ℝ) : ℝ := -(2*stringTension α*L^2/Z)*a*I2 a

theorem actual_renormalized_energy {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (Zp : 0 < Z) (L α : ℝ) :
    Tendsto (cutoffEnergy a Z L α) (𝓝[>] 0) (𝓝 (renEnergy a Z L α)) := by
  have T := ((primitive_UV ha).sub ((shape_integral_UV ha).const_mul a)).const_mul
    (2*stringTension α*L^2/Z)
  have H : (2*stringTension α*L^2/Z)*(0-a*I2 a)=renEnergy a Z L α := by
    unfold renEnergy;ring
  rw [H] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0 < Real.pi/2 by positivity)] with δ h
  exact (cutoff_energy_exact ha ha1 Zp h.1 h.2.le L α).symm

#print axioms integral_identity
#print axioms cutoff_energy_exact
#print axioms actual_renormalized_energy
end AdS5CFT4.Moduli.InternalWilson
