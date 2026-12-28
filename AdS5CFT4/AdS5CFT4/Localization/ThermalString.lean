import AdS5CFT4.Localization.QuarkPotential
import AdS5CFT4.Moduli.D3BlackThermal

/-! # Thermal static quark string: the actual AdS₅ black factor
We set AdS radius and horizon depth to one (u=1/z in areal gauge). The
static string sees f(z)=1−z⁴, not the old AdS₄ blackening polynomial.
The powers four cancel in f(Zt)−t⁴ f(Z)=1−t⁴, producing a simple,
integrable uniform bound including the horizon limit. -/
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.ThermalString
open WilsonDisk QuarkPotential

def black (z : ℝ) := 1-z^4

theorem from_five_dimensional_lapse (z : ℝ) :
    AdS5CFT4.Moduli.Black.lapse 1 1 z⁻¹ = black z/z^2 := by
  by_cases hz : z=0
  · simp [hz,black,AdS5CFT4.Moduli.Black.lapse]
  · unfold AdS5CFT4.Moduli.Black.lapse black;field_simp [hz]

def metric5 (z : ℝ) (u v : Point) := (black z*u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3+u 4*v 4/black z)/z^2
def gram5 (z : ℝ) (u v : Point) := sqrt (metric5 z u u*metric5 z v v-(metric5 z u v)^2)
def area (z p : ℝ) := sqrt (1+black z*p^2)/z^2

theorem actual_static_density {z : ℝ} (hz : z∈Ioo (0:ℝ) 1) (p : ℝ) :
    gram5 z timeTangent (branchTangent p) = area z p := by
  have hb : 0<black z := VacuumStripMath.turnPositive hz
  unfold gram5 metric5 area
  simp [timeTangent,branchTangent]
  rw [show black z/z^2*((p*p+(black z)⁻¹)/z^2)=(1+black z*p^2)/(z^2)^2 by
    field_simp [hb.ne',hz.1.ne'] <;> ring,sqrt_div (by positivity),sqrt_sq (sq_nonneg _)]

theorem actual_rim {z : ℝ} (hz : 0<z) :
    sqrt (metric5 z timeTangent timeTangent) = sqrt (black z)/z := by
  simp [metric5,timeTangent]
  rw [sqrt_div' _ (sq_nonneg z),sqrt_sq hz.le]

theorem true_cutoff_term :
    Tendsto (fun ε : ℝ ↦ (1/ε - sqrt (metric5 ε timeTangent timeTangent)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : ContinuousAt (fun ε : ℝ ↦ ε^3/(1+sqrt (black ε))) 0 := by
    unfold black;fun_prop (disch:=positivity)
  have H := h.continuousWithinAt (s:=Ioi 0)
  change Tendsto _ _ (𝓝 ((0:ℝ)^3/(1+sqrt (black 0)))) at H
  simp only [zero_pow (by decide : 3≠0),zero_div] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with ε he h1
  have e : ε∈Ioo (0:ℝ) 1 := ⟨he,h1⟩
  rw [actual_rim e.1]
  have hs : sqrt (black ε)^2=1-ε^4 := sq_sqrt (VacuumStripMath.turnPositive e).le
  field_simp [e.1.ne',show 1+sqrt (black ε)≠0 by positivity]
  nlinarith only [hs]

/-- x'(z) on the translated connected string with maximal depth Z; argument t=z/Z. -/
def slope (Z t : ℝ) := VacuumStripMath.turnSlope t*(sqrt (black Z)/sqrt (black (Z*t)))

theorem black_factor_cancellation (Z t : ℝ) : black (Z*t)-t^4*black Z=1-t^4 := by
  unfold black;ring

theorem interior_scaled {Z t : ℝ} (hZ : Z∈Icc (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    0<black (Z*t) := by
  have zle : Z*t≤t := by simpa using mul_le_mul_of_nonneg_right hZ.2 ht.1.le
  exact sub_pos.mpr (pow_lt_one₀ (mul_nonneg hZ.1 ht.1.le) (zle.trans_lt ht.2) (by norm_num))

theorem slope_bound {Z t : ℝ} (hZ : Z∈Icc (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    0≤slope Z t ∧ slope Z t≤VacuumStripMath.turnSlope t := by
  have h : black Z ≤ black (Z*t) := by
    unfold black
    apply sub_le_sub_left
    apply pow_le_pow_left₀ (mul_nonneg hZ.1 ht.1.le)
    simpa using mul_le_mul_of_nonneg_left ht.2.le hZ.1
  have den := sqrt_pos.mpr (interior_scaled hZ ht)
  unfold slope
  exact ⟨mul_nonneg (VacuumStripMath.turnSlope_nonneg _) (div_nonneg (sqrt_nonneg _) den.le),
    (mul_le_mul_of_nonneg_left ((div_le_one den).mpr (sqrt_le_sqrt h)) (VacuumStripMath.turnSlope_nonneg _)).trans_eq (mul_one _)⟩

theorem momentum_on_shell {Z t : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    black (Z*t)*slope Z t / ((Z*t)^2*sqrt (1+black (Z*t)*(slope Z t)^2)) =
      sqrt (black Z)/Z^2 := by
  have b := interior_scaled (Ioo_subset_Icc_self hZ) ht
  have a := VacuumStripMath.turnPositive ht
  have hbase : 0<black Z := VacuumStripMath.turnPositive hZ
  have densitySq : 1+black (Z*t)*(slope Z t)^2 = black (Z*t)/(1-t^4) := by
    unfold slope VacuumStripMath.turnSlope
    rw [mul_pow,div_pow,div_pow,sq_sqrt b.le,sq_sqrt a.le,sq_sqrt hbase.le]
    field_simp [b.ne',a.ne']
    linear_combination (norm:=ring_nf) -(black_factor_cancellation Z t)
  rw [densitySq,sqrt_div b.le]
  unfold slope VacuumStripMath.turnSlope
  field_simp [hZ.1.ne',ht.1.ne',(sqrt_pos.mpr b).ne',(sqrt_pos.mpr a).ne']
  nlinarith only [sq_sqrt b.le]

theorem slope_int {Z : ℝ} (hZ : Z∈Icc (0:ℝ) 1) : IntegrableOn (slope Z) (Ioo 0 1) := by
  apply VacuumStripMath.slope_integrable.mono' (by apply Measurable.aestronglyMeasurable;unfold slope VacuumStripMath.turnSlope black;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  have h := slope_bound hZ ht
  simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

def width (Z : ℝ) := 2*Z*(∫ t in Ioo (0:ℝ) 1,slope Z t)

theorem mean_continuous : ContinuousOn (fun Z ↦ ∫t in Ioo (0:ℝ) 1,slope Z t) (Icc 0 1) := by
  apply continuousOn_of_dominated (bound:=VacuumStripMath.turnSlope)
  · intro Z _;apply Measurable.aestronglyMeasurable;unfold slope VacuumStripMath.turnSlope black;fun_prop
  · intro Z hZ;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have h := slope_bound hZ ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  · exact VacuumStripMath.slope_integrable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    apply continuousOn_const.mul
    apply ContinuousOn.div
    · unfold black;fun_prop
    · unfold black;fun_prop
    · exact fun Z hZ ↦ (sqrt_pos.mpr (interior_scaled hZ ht)).ne'

theorem width_continuous : ContinuousOn width (Icc 0 1) :=
  (continuousOn_const.mul continuous_id.continuousOn).mul mean_continuous

theorem width_endpoints : width 0=0 ∧ width 1=0 := by simp [width,slope,black]

theorem width_positive {Z : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) : 0<width Z := by
  have i := slope_int (Ioo_subset_Icc_self hZ)
  have hp (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : 0<slope Z t := by
    unfold slope VacuumStripMath.turnSlope
    have h := VacuumStripMath.turnPositive ht
    have z : 0<black Z := VacuumStripMath.turnPositive hZ
    have b := interior_scaled (Ioo_subset_Icc_self hZ) ht
    exact mul_pos (div_pos (sq_pos_of_pos ht.1) (sqrt_pos.mpr h)) (div_pos (sqrt_pos.mpr z) (sqrt_pos.mpr b))
  have np : 0≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] slope Z := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht using (hp t ht).le
  have pos : 0<∫t in Ioo (0:ℝ) 1, slope Z t := by
    apply (integral_pos_iff_support_of_nonneg_ae np i).mpr
    have h : 0<(volume.restrict (Ioo (0:ℝ) 1)) (Ioo (0:ℝ) 1) := by simp [Measure.restrict_apply measurableSet_Ioo]
    exact h.trans_le (measure_mono (fun t ht ↦ (hp t ht).ne'))
  exact mul_pos (mul_pos (by norm_num) hZ.1) pos

/- Only this final compactness/IVT argument is common to arbitrary blackening profiles.
Adapted from 4/3 WilsonThermalScreening, SHA-256 e7d8f4b8cb3e92cfb6925c0322c7489c3ac5613627d9a297be030cdda85c5794. -/
theorem maximal_connected_separation :
    ∃ Z:ℝ,Z∈Ioo 0 1 ∧ 0<width Z ∧ ∀ z∈Icc (0:ℝ) 1,width z≤width Z:=by
  obtain ⟨Z,hZ,M⟩:=isCompact_Icc.exists_isMaxOn (⟨(1/2:ℝ),by norm_num⟩ : (Icc (0:ℝ) 1).Nonempty) width_continuous
  have half:0<width (1/2):=width_positive (by norm_num)
  have p:0<width Z:=half.trans_le (M (by norm_num : (1/2:ℝ)∈Icc 0 1))
  have Z0:Z≠0:=by intro eq;rw [eq,width_endpoints.1] at p;exact (lt_irrefl _ p)
  have Z1:Z≠1:=by intro eq;rw [eq,width_endpoints.2] at p;exact (lt_irrefl _ p)
  exact ⟨Z,⟨lt_of_le_of_ne hZ.1 Z0.symm,lt_of_le_of_ne hZ.2 Z1⟩,p,M⟩

theorem two_connected_depths {Z w:ℝ}(hz:Z∈Ioo 0 1)(hw:0<w)(hW:w<width Z):
    ∃ a b:ℝ,0<a ∧ a<Z ∧ Z<b ∧ b<1 ∧ width a=w ∧ width b=w:=by
  have c1:ContinuousOn width (Icc 0 Z):=width_continuous.mono (Icc_subset_Icc le_rfl hz.2.le)
  have c2:ContinuousOn width (Icc Z 1):=width_continuous.mono (Icc_subset_Icc hz.1.le le_rfl)
  have hw1:w∈Icc (width 0) (width Z):=⟨by rw [width_endpoints.1];exact hw.le,hW.le⟩
  have hw2:w∈Icc (width 1) (width Z):=⟨by rw [width_endpoints.2];exact hw.le,hW.le⟩
  obtain ⟨a,ha,ea⟩:=intermediate_value_Icc hz.1.le c1 hw1
  obtain ⟨b,hb,eb⟩:=intermediate_value_Icc' hz.2.le c2 hw2
  have a0:a≠0:=by intro e;rw [e,width_endpoints.1] at ea;linarith
  have az:a≠Z:=by intro e;rw [e] at ea;linarith
  have bz:b≠Z:=by intro e;rw [e] at eb;linarith
  have b1:b≠1:=by intro e;rw [e,width_endpoints.2] at eb;linarith
  exact ⟨a,b,lt_of_le_of_ne ha.1 a0.symm,lt_of_le_of_ne ha.2 az,lt_of_le_of_ne hb.1 bz.symm,lt_of_le_of_ne hb.2 b1,ea,eb⟩

#print axioms momentum_on_shell
#print axioms two_connected_depths
end AdS5CFT4.Localization.ThermalString
