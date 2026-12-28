import AdS5CFT4.Moduli.D3InternalWilsonEnergy

/-! The actual connected full string, not two independently postulated
half solutions at the turning point. The same regular parametric chart
extends all the way from phi=0 to pi. Reflection around pi/2 makes the
physical endpoint separation and relative S5 angle the doubled
integrals, and makes the cutoff energy a true full-worldsheet integral.
-/
noncomputable section
namespace AdS5CFT4.Moduli.InternalWilson
open Real MeasureTheory Set Causal
open scoped Interval

theorem reflected_den (a φ : ℝ) : den a (Real.pi-φ)=den a φ := by simp [den,sin_pi_sub]
theorem reflected_xVel (a Z φ : ℝ) : xVel a Z (Real.pi-φ)=xVel a Z φ := by
  simp [xVel,sin_pi_sub,reflected_den]
theorem reflected_angleVel (a φ : ℝ) : angleVel a (Real.pi-φ)=angleVel a φ := by
  simp [angleVel,reflected_den]

theorem double_reflection (f : ℝ→ℝ) (δ : ℝ)
    (h₁ : IntervalIntegrable f volume δ (Real.pi/2))
    (h₂ : IntervalIntegrable f volume (Real.pi/2) (Real.pi-δ))
    (hR : ∀ t ∈ uIcc δ (Real.pi/2),f (Real.pi-t)=f t) :
    (∫ t in δ..(Real.pi-δ),f t)=2*(∫ t in δ..(Real.pi/2),f t) := by
  have E : (∫ t in δ..(Real.pi/2),f t) =
      ∫ t in δ..(Real.pi/2),f (Real.pi-t) :=
    intervalIntegral.integral_congr fun t ht ↦ (hR t ht).symm
  have R := intervalIntegral.integral_comp_sub_left (a:=δ) (b:=Real.pi/2) f Real.pi
  have H : Real.pi-Real.pi/2=Real.pi/2 := by ring
  rw [H] at R
  rw [R] at E
  rw [←intervalIntegral.integral_add_adjacent_intervals h₁ h₂,←E]
  ring

theorem actual_full_boundary_separation {a : ℝ} (ha : 0 ≤ a) (Z : ℝ) :
    xPos a Z Real.pi-xPos a Z 0=separation a Z := by
  have C := continuous_xVel ha Z
  have E := double_reflection (xVel a Z) 0 (C.intervalIntegrable _ _)
    (C.intervalIntegrable _ _) (fun t _ ↦ reflected_xVel a Z t)
  simpa [xPos,separation] using E

theorem actual_full_internal_angle {a : ℝ} (ha : 0 ≤ a) :
    anglePos a Real.pi-anglePos a 0=internalAngle a := by
  have C := continuous_angleVel ha
  have E := double_reflection (angleVel a) 0 (C.intervalIntegrable _ _)
    (C.intervalIntegrable _ _) (fun t _ ↦ reflected_angleVel a t)
  simpa [anglePos,internalAngle] using E

/-- The measured relative polarization of the two genuine S5 endpoints
is cos(internalAngle), for arbitrary orthonormal choice of charge plane. -/
theorem actual_end_polarizations (B : OrthoPair) {a : ℝ} (ha : 0 ≤ a) :
    inner ℝ (greatCircle B 1 (anglePos a 0)).val (greatCircle B 1 (anglePos a Real.pi)).val =
      cos (internalAngle a) := by
  have Z : anglePos a 0=0 := by simp [anglePos]
  have H := actual_full_internal_angle ha
  rw [Z,sub_zero] at H
  rw [Z,H]
  simp only [greatCircle,one_mul,cos_zero,sin_zero,OrthoPair.combine,
    one_smul,zero_smul,add_zero,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,B.n₀,one_pow,B.orth,mul_one,mul_zero]

def profileLag (a Z L φ : ℝ) : ℝ :=
  lag L (zPos Z φ) (xVel a Z φ) (zVel Z φ) (angleVel a φ)

theorem reflected_profileLag {a Z t : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (Zp : 0 < Z) (sp : 0 < sin t) (L : ℝ) :
    profileLag a Z L (Real.pi-t)=profileLag a Z L t := by
  unfold profileLag
  rw [original_profile_lag ha ha1 Zp L _ (by simpa [sin_pi_sub] using sp),
    original_profile_lag ha ha1 Zp L _ sp,sin_pi_sub,reflected_den]

theorem profileLag_cont {a Z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (Zp : 0 < Z)
    (L : ℝ) : ContinuousOn (profileLag a Z L) (Ioo 0 Real.pi) := by
  have H : ContinuousOn (fun φ : ℝ ↦ L^2/(Z*sin φ^2*den a φ)) (Ioo 0 Real.pi) :=
    continuous_const.continuousOn.div
      (((continuous_const.mul (continuous_sin.pow 2)).mul (continuous_den a)).continuousOn)
      (fun t ht ↦ mul_ne_zero (mul_ne_zero Zp.ne'
        (pow_ne_zero 2 (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne')) (den_pos ha t).ne')
  exact H.congr fun t ht ↦ original_profile_lag ha ha1 Zp L t (sin_pos_of_pos_of_lt_pi ht.1 ht.2)

def fullCutoff (a Z L α δ : ℝ) : ℝ :=
  stringTension α*((∫ t in δ..(Real.pi-δ),profileLag a Z L t)-2*L^2/(Z*sin δ))

theorem actual_full_cutoff {a Z δ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (Zp : 0 < Z) (dp : 0 < δ) (dh : δ ≤ Real.pi/2) (L α : ℝ) :
    fullCutoff a Z L α δ=cutoffEnergy a Z L α δ := by
  have C := profileLag_cont ha ha1 Zp L
  have U₁ : uIcc δ (Real.pi/2) ⊆ Ioo 0 Real.pi := by
    rw [uIcc_of_le dh]
    intro t ht
    exact ⟨dp.trans_le ht.1,ht.2.trans_lt (by linarith [Real.pi_pos])⟩
  have H₂ : Real.pi/2≤Real.pi-δ := by linarith
  have U₂ : uIcc (Real.pi/2) (Real.pi-δ) ⊆ Ioo 0 Real.pi := by
    rw [uIcc_of_le H₂]
    intro t ht
    exact ⟨(by positivity : 0<Real.pi/2).trans_le ht.1,ht.2.trans_lt (by linarith)⟩
  have R := double_reflection (profileLag a Z L) δ
    ((C.mono U₁).intervalIntegrable) ((C.mono U₂).intervalIntegrable)
    (fun t ht ↦ reflected_profileLag ha ha1 Zp (sin_pos_of_pos_of_lt_pi (U₁ ht).1 (U₁ ht).2) L)
  unfold fullCutoff
  rw [R]
  unfold cutoffEnergy profileLag
  ring

#print axioms actual_full_boundary_separation
#print axioms actual_end_polarizations
#print axioms actual_full_cutoff
end AdS5CFT4.Moduli.InternalWilson
