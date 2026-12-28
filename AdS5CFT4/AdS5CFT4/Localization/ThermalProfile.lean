import AdS5CFT4.Localization.ThermalString

/-! # Genuine static thermal contour and uniqueness of its local branch
The extremal has actual derivatives, joins two boundary worldlines at
the turning radius, and saturates the conserved momentum. At fixed depth
the positive slope is uniquely determined, not defined by circular reasoning. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ThermalString

def arc (Z t : ℝ) := ∫ v in (0:ℝ)..t, slope Z v

theorem arc_endpoints {Z : ℝ} : arc Z 0=0 ∧ 2*Z*arc Z 1=width Z := by
  simp [arc,width,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem arc_deriv {Z t : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (arc Z) (slope Z t) t := by
  have c : ContinuousAt (slope Z) t := by
    unfold slope VacuumStripMath.turnSlope black
    fun_prop (disch := first | exact (sqrt_pos.mpr (interior_scaled (Ioo_subset_Icc_self hZ) ht)).ne' |
      exact (sqrt_pos.mpr (VacuumStripMath.turnPositive ht)).ne')
  have full : IntervalIntegrable (slope Z) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (slope_int (Ioo_subset_Icc_self hZ))
  have loc : IntervalIntegrable (slope Z) volume 0 t := full.mono_set (by
    rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc le_rfl ht.2.le)
  apply intervalIntegral.integral_hasDerivAt_right loc
  · apply StronglyMeasurable.stronglyMeasurableAtFilter
    apply Measurable.stronglyMeasurable;unfold slope VacuumStripMath.turnSlope black;fun_prop
  · exact c

def left (Z z : ℝ) := -width Z/2+Z*arc Z (z/Z)
def right (Z z : ℝ) := -left Z z

theorem joined_branches {Z : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) :
    left Z 0= -width Z/2 ∧ right Z 0=width Z/2 ∧ left Z Z=0 ∧ right Z Z=0 := by
  have h := arc_endpoints (Z:=Z)
  simp only [left,right,zero_div,h.1,mul_zero,add_zero,div_self hZ.1.ne']
  refine ⟨trivial,?_,?_,?_⟩ <;> linarith only [h.2]

theorem left_deriv {Z z : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) (hz : z∈Ioo (0:ℝ) Z) :
    HasDerivAt (left Z) (slope Z (z/Z)) z := by
  have H := (arc_deriv hZ (show z/Z∈Ioo (0:ℝ) 1 from
    ⟨div_pos hz.1 hZ.1,(div_lt_one hZ.1).2 hz.2⟩)).comp z ((hasDerivAt_id' z).div_const Z)
  apply ((H.const_mul Z).const_add (-width Z/2)).congr_deriv
  field_simp [hZ.1.ne']

theorem right_deriv {Z z : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) (hz : z∈Ioo (0:ℝ) Z) :
    HasDerivAt (right Z) (-slope Z (z/Z)) z := (left_deriv hZ hz).neg

def momentum (z p : ℝ) := black z*p/(z^2*sqrt (1+black z*p^2))

theorem momentum_injective {z p q : ℝ} (hz : z∈Ioo (0:ℝ) 1) (hp : 0≤p) (hq : 0≤q)
    (e : momentum z p=momentum z q) : p=q := by
  have hb : 0<black z := VacuumStripMath.turnPositive hz
  have a : 0<1+black z*p^2 := by positivity
  have b : 0<1+black z*q^2 := by positivity
  unfold momentum at e
  field_simp [hz.1.ne',(sqrt_pos.mpr a).ne',(sqrt_pos.mpr b).ne', hb.ne'] at e
  have h := congrArg (fun x : ℝ ↦ x^2) e
  simp only [mul_pow,sq_sqrt a.le,sq_sqrt b.le] at h
  apply (sq_eq_sq₀ hp hq).mp
  nlinarith only [h]

theorem unique_slope {Z t p : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1)
    (hp : 0≤p) (eq : momentum (Z*t) p=sqrt (black Z)/Z^2) : p=slope Z t := by
  have iz : Z*t∈Ioo (0:ℝ) 1 := ⟨mul_pos hZ.1 ht.1,
    (show Z*t≤t by simpa using mul_le_mul_of_nonneg_right hZ.2.le ht.1.le).trans_lt ht.2⟩
  exact momentum_injective iz hp (slope_bound (Ioo_subset_Icc_self hZ) ht).1
    (eq.trans (momentum_on_shell hZ ht).symm)

theorem canonical_momentum {z : ℝ} (hz : z∈Ioo (0:ℝ) 1) (p : ℝ) :
    HasDerivAt (area z) (momentum z p) p := by
  have h := (((hasDerivAt_id' p).fun_pow 2).const_mul (black z)).const_add 1
  have hb : 0<black z := VacuumStripMath.turnPositive hz
  apply ((h.sqrt (show 1+black z*p^2≠0 by positivity)).div_const (z^2)).congr_deriv
  unfold momentum;ring

theorem turns_vertical {Z : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) : Tendsto (slope Z) (𝓝[<] (1:ℝ)) atTop := by
  have hZ' : 0<black Z := VacuumStripMath.turnPositive hZ
  have c : ContinuousAt (fun t : ℝ ↦ sqrt (1-t^4)*sqrt (black (Z*t)) /
      (t^2*sqrt (black Z))) 1 := by have hb : 0<1-Z^4 := hZ';unfold black;fun_prop (disch := positivity)
  have eq : sqrt (1-(1:ℝ)^4)*sqrt (black (Z*1))/((1:ℝ)^2*sqrt (black Z))=0 := by simp
  have T := c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  rw [eq] at T
  have near : ∀ᶠ t : ℝ in 𝓝[<] 1,t∈Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t h1 h0 using ⟨h0,h1⟩
  have TP : Tendsto (fun t : ℝ ↦ sqrt (1-t^4)*sqrt (black (Z*t)) / (t^2*sqrt (black Z)))
      (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨T,?_⟩
    filter_upwards [near] with t ht
    exact div_pos (mul_pos (sqrt_pos.mpr (VacuumStripMath.turnPositive ht))
      (sqrt_pos.mpr (interior_scaled (Ioo_subset_Icc_self hZ) ht))) (mul_pos (sq_pos_of_pos ht.1) (sqrt_pos.mpr hZ'))
  apply TP.inv_tendsto_nhdsGT_zero.congr'
  filter_upwards with t
  unfold slope VacuumStripMath.turnSlope
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

#print axioms unique_slope
#print axioms turns_vertical
end AdS5CFT4.Localization.ThermalString
