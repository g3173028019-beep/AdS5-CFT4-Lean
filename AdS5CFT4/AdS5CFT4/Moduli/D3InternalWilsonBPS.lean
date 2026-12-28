import AdS5CFT4.Moduli.D3InternalWilsonEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The exact near-antipodal endpoint asymptotics of the same actual
connected string saddle. Continuous parameter integrals are justified
on a nonnegative-parameter extension, and the angular departure is
divided by its small parameter using an exact rationalized integrand.
No uncontrolled differentiation of a UV-divergent integral is used. -/
noncomputable section
namespace AdS5CFT4.Moduli.InternalWilson
open Real MeasureTheory Set Filter
open scoped Interval Topology

def I0Ext (a : ℝ) : ℝ := I0 (max a 0)
def I2Ext (a : ℝ) : ℝ := I2 (max a 0)
def safeDen (p : ℝ×ℝ) : ℝ := den (max p.1 0) p.2
def J0 (a : ℝ) : ℝ := ∫ φ in (0:ℝ)..(Real.pi/2),
  sin φ^2/(den (max a 0) φ*(den (max a 0) φ+1))

theorem safeDen_cont : Continuous safeDen := by unfold safeDen den;fun_prop
theorem safeDen_pos (p : ℝ×ℝ) : 0 < safeDen p := den_pos (le_max_right _ _) _

theorem I0Ext_cont : Continuous I0Ext := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact safeDen_cont.inv₀ fun p ↦ (safeDen_pos p).ne'

theorem I2Ext_cont : Continuous I2Ext := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (by fun_prop : Continuous (fun p : ℝ×ℝ ↦ sin p.2^2)).div
    safeDen_cont (fun p ↦ (safeDen_pos p).ne')

theorem J0_cont : Continuous J0 := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (by fun_prop : Continuous (fun p : ℝ×ℝ ↦ sin p.2^2)).div
    (safeDen_cont.mul (safeDen_cont.add continuous_const))
    (fun p ↦ mul_ne_zero (safeDen_pos p).ne' (add_pos (safeDen_pos p) zero_lt_one).ne')

theorem zero_I0 : I0 0 = Real.pi/2 := by simp [I0,den]
theorem zero_I2 : I2 0 = Real.pi/4 := by
  simp [I2,den,integral_sin_sq];ring

theorem zero_J0 : J0 0 = Real.pi/8 := by
  unfold J0
  simp only [max_self,den,zero_mul,add_zero,sqrt_one,one_mul]
  have E : (fun φ : ℝ ↦ sin φ^2/(1*(1+1))) = fun φ ↦ (1/2)*sin φ^2 := by
    funext φ;ring
  -- normalize the harmless constant denominator in the integrand
  rw [show (fun φ : ℝ ↦ sin φ^2/(1+1)) =
      (fun φ : ℝ ↦ (1/2)*sin φ^2) by funext φ;ring]
  rw [intervalIntegral.integral_const_mul,integral_sin_sq]
  simp;ring

theorem I2_limit : Tendsto I2 (𝓝[>] 0) (𝓝 (Real.pi/4)) := by
  have H : Tendsto I2Ext (𝓝[>] 0) (𝓝 (Real.pi/4)) := by
    simpa [I2Ext,zero_I2] using (I2Ext_cont.continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a (ha:0<a)
  simp [I2Ext,max_eq_left ha.le]

theorem J0_limit : Tendsto J0 (𝓝[>] 0) (𝓝 (Real.pi/8)) := by
  simpa [zero_J0] using (J0_cont.continuousAt (x:=0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem I2_positive {a : ℝ} (ha : 0 ≤ a) : 0 < I2 a := by
  let c := sqrt (1+a)
  have cp : 0 < c := Real.sqrt_pos.2 (by positivity)
  have H : ∀ φ : ℝ,den a φ ≤ c := by
    intro φ
    unfold den c
    apply Real.sqrt_le_sqrt
    have G : sin φ^2≤1 := by nlinarith [sin_sq_add_cos_sq φ,sq_nonneg (cos φ)]
    linarith [mul_le_mul_of_nonneg_left G ha]
  have M := intervalIntegral.integral_mono_on (μ:=volume)
    (show 0 ≤ Real.pi/2 by positivity)
    ((continuous_sin.pow 2 |>.div_const c).intervalIntegrable _ _)
    ((continuous_shape a ha).intervalIntegrable _ _)
    (fun φ _ ↦ div_le_div_of_nonneg_left (sq_nonneg _) (den_pos ha φ) (H φ))
  have E : (∫ φ in (0:ℝ)..(Real.pi/2),sin φ^2/c) = (Real.pi/4)/c := by
    rw [intervalIntegral.integral_div,integral_sin_sq];simp;ring
  simp only [Pi.pow_apply] at M
  rw [E] at M
  exact (div_pos (by positivity) cp).trans_le M

/-- Exact finite relation, obtained pointwise by rationalizing
1−1/sqrt(1+a sin²φ) and then integrating over a regular compact range. -/
theorem I0_departure {a : ℝ} (ha : 0 ≤ a) :
    Real.pi/2-I0 a=a*J0 a := by
  have E : ∀ φ : ℝ,1-(den a φ)⁻¹ = a*(sin φ^2/(den a φ*(den a φ+1))) := by
    intro φ
    have p := den_pos ha φ
    field_simp [p.ne',(add_pos p zero_lt_one).ne']
    nlinarith [den_sq ha φ]
  unfold I0 J0
  rw [max_eq_left ha,←intervalIntegral.integral_const_mul]
  have H := (continuous_den a).inv₀ (fun φ ↦ (den_pos ha φ).ne')
  have D := intervalIntegral.integral_sub (μ:=volume) (intervalIntegrable_const (c:=(1:ℝ)))
    (H.intervalIntegrable 0 (Real.pi/2))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,Pi.inv_apply] at D
  rw [←D]
  exact intervalIntegral.integral_congr fun φ _ ↦ E φ

/-- The actual internal angle has a linear departure coefficient from
the antipodal BPS endpoint, stronger than mere continuity. -/
theorem angle_departure_exact {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (Real.pi-internalAngle a)/a =
      Real.pi/(1+sqrt (1-a))+2*sqrt (1-a)*J0 a := by
  have S:=Real.sq_sqrt (sub_nonneg.mpr ha1)
  have P:0 < 1+sqrt (1-a) := by positivity
  have E:=I0_departure ha.le
  rw [internalAngle_eq]
  field_simp [ha.ne',P.ne']
  -- Keep the exact rationalization independent of the shape integral.
  have B : I0 a=Real.pi/2-a*J0 a := by linarith
  rw [B]
  linear_combination -Real.pi*S

theorem partial_angle_limit :
    Tendsto (fun a ↦ (Real.pi-internalAngle a)/a) (𝓝[>] 0) (𝓝 (3*Real.pi/4)) := by
  have H : Tendsto (fun a : ℝ ↦ sqrt (1-a)) (𝓝[>] 0) (𝓝 1) := by
    have C : Continuous (fun a : ℝ ↦ sqrt (1-a)) := by fun_prop
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have Cpi : Tendsto (fun _ : ℝ ↦ Real.pi) (𝓝[>] 0) (𝓝 Real.pi) := tendsto_const_nhds
  have C1 : Tendsto (fun _ : ℝ ↦ (1:ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have T := (Cpi.div (C1.add H) (show 1+1≠(0:ℝ) by norm_num)).add
    ((H.const_mul 2).mul J0_limit)
  have E : Real.pi/(1+1)+2*1*(Real.pi/8)=3*Real.pi/4 := by ring
  have T' : Tendsto (fun a : ℝ ↦ Real.pi/(1+sqrt (1-a))+2*sqrt (1-a)*J0 a)
      (𝓝[>] 0) (𝓝 (3*Real.pi/4)) := by
    rw [←E]
    exact T
  apply T'.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with a h
  exact (angle_departure_exact h.1 h.2.le).symm

/-- At fixed physical separation d the actual maximum depth is fixed
by the independently integrated boundary coordinate, not by an energy
matching prescription. -/
def chosenDepth (a d : ℝ) : ℝ := d/(2*sqrt a*I2 a)

theorem chosen_depth_pos {a d : ℝ} (ha : 0 < a) (dp : 0 < d) :
    0 < chosenDepth a d := by
  unfold chosenDepth
  exact div_pos dp (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 ha)) (I2_positive ha.le))

theorem actual_separation_fixed {a d : ℝ} (ha : 0 < a) :
    separation a (chosenDepth a d)=d := by
  rw [separation_eq]
  unfold chosenDepth
  field_simp [(Real.sqrt_pos.2 ha).ne',(I2_positive ha.le).ne'] <;>ring

theorem energy_fixed {a d : ℝ} (ha : 0 < a) (dp : 0 < d) (L α : ℝ) :
    renEnergy a (chosenDepth a d) L α =
      -4*stringTension α*L^2/d*(a*sqrt a)*I2 a^2 := by
  unfold renEnergy chosenDepth
  field_simp [dp.ne',(Real.sqrt_pos.2 ha).ne',(I2_positive ha.le).ne'] <;>ring

#print axioms I2_positive
#print axioms I0_departure
#print axioms partial_angle_limit
#print axioms actual_separation_fixed
#print axioms energy_fixed
end AdS5CFT4.Moduli.InternalWilson
