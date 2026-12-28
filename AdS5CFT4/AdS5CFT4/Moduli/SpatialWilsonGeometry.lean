import AdS5CFT4.Localization.ThermalString
/-! Finite temperature **spatial** rectangular Wilson saddle:
both long and short sides lie in a boundary equal-time slice.
The actual black-AdS5 pullback differs from the timelike
thermal pair, by the radial black factor inside NG rather
than multiplying the branch slope. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialWilson
open Real Filter Set MeasureTheory
open scoped Topology
open Localization ThermalString QuarkPotential

def longTangent:WilsonDisk.Point:=![0,0,1,0,0]
def spatialArea(z p:ℝ):ℝ:=sqrt (p^2+(black z)⁻¹)/z^2
def momentum(z p:ℝ):ℝ:=p/(z^2*sqrt (p^2+(black z)⁻¹))
def slope(Z t:ℝ):ℝ:=VacuumStripMath.turnSlope t/sqrt (black (Z*t))
def width(Z:ℝ):ℝ:=2*Z*(∫ t in Ioo (0:ℝ) 1,slope Z t)
def remRatio(Z t:ℝ):ℝ:=sqrt (black t)/sqrt (black (Z*t))

theorem actual_spatial_area{z:ℝ}(hz:z∈Ioo (0:ℝ) 1)(p:ℝ):
    gram5 z longTangent (branchTangent p)=spatialArea z p:=by
  have B:=VacuumStripMath.turnPositive hz
  unfold gram5 metric5 spatialArea
  simp [longTangent,branchTangent]
  rw [show (z^2)⁻¹*((p*p+(black z)⁻¹)/z^2)=(p^2+(black z)⁻¹)/(z^2)^2 by field_simp [hz.1.ne'] <;>ring,
    sqrt_div' _ (sq_nonneg (z^2)),sqrt_sq (sq_nonneg z)]

theorem actual_spatial_momentum{z:ℝ}(hz:z∈Ioo (0:ℝ) 1)(p:ℝ):
    HasDerivAt (spatialArea z) (momentum z p) p:=by
  have B:0<black z:=VacuumStripMath.turnPositive hz
  have D:=(((hasDerivAt_id' p).pow 2).add_const ((black z)⁻¹)).sqrt (show p^2+(black z)⁻¹≠0 by positivity)
  unfold spatialArea momentum
  apply (D.div_const (z^2)).congr_deriv
  simp only [Pi.pow_apply];ring

theorem actual_slope_sq{Z t:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
    slope Z t^2+(black (Z*t))⁻¹=1/(black t*black (Z*t)):=by
  have A:0<black t:=VacuumStripMath.turnPositive ht
  have B:=interior_scaled (Ioo_subset_Icc_self hZ) ht
  unfold slope VacuumStripMath.turnSlope
  rw [div_pow,div_pow,sq_sqrt (show 0≤1-t^4 from A.le),sq_sqrt B.le]
  unfold black at *
  field_simp [A.ne',B.ne'] <;>ring

theorem actual_momentum_constant{Z t:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
    momentum (Z*t) (slope Z t)=1/Z^2:=by
  have A:0<black t:=VacuumStripMath.turnPositive ht
  have B:=interior_scaled (Ioo_subset_Icc_self hZ) ht
  unfold momentum
  rw [actual_slope_sq hZ ht,sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one,sqrt_mul A.le]
  unfold slope VacuumStripMath.turnSlope
  change (t^2/sqrt (black t)/sqrt (black (Z*t)))/((Z*t)^2*(1/(sqrt (black t)*sqrt (black (Z*t)))))=1/Z^2
  field_simp [hZ.1.ne',ht.1.ne',(sqrt_pos.mpr A).ne',(sqrt_pos.mpr B).ne'] <;>ring
  rw [mul_comm t Z,mul_inv_cancel₀ (sqrt_pos.mpr B).ne']

theorem spatial_slope_nonneg{Z t:ℝ}:0≤slope Z t:=by
  unfold slope;exact div_nonneg (VacuumStripMath.turnSlope_nonneg _) (sqrt_nonneg _)
theorem spatial_slope_integrable{Z:ℝ}(hZ:Z∈Ioo (0:ℝ) 1):
    IntegrableOn (slope Z) (Ioo 0 1):=by
  have bz:=VacuumStripMath.turnPositive hZ
  apply (VacuumStripMath.slope_integrable.div_const (sqrt (black Z))).mono'
  · unfold slope VacuumStripMath.turnSlope black;apply Measurable.aestronglyMeasurable;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg spatial_slope_nonneg]
    unfold slope
    apply div_le_div_of_nonneg_left (VacuumStripMath.turnSlope_nonneg _) (sqrt_pos.mpr bz)
    apply sqrt_le_sqrt
    unfold black
    apply sub_le_sub_left
    exact pow_le_pow_left₀ (mul_nonneg hZ.1.le ht.1.le) (show Z*t≤Z by nlinarith [mul_nonneg hZ.1.le (sub_nonneg.mpr ht.2.le)]) 4

def arc(Z t:ℝ):ℝ:=∫ v in (0:ℝ)..t,slope Z v

theorem actual_arc_derivative{Z t:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt (arc Z) (slope Z t) t:=by
  have C:ContinuousAt (slope Z) t:=by
    unfold slope VacuumStripMath.turnSlope black
    fun_prop (disch:=first | exact (sqrt_pos.mpr (interior_scaled (Ioo_subset_Icc_self hZ) ht)).ne' |
      exact (sqrt_pos.mpr (VacuumStripMath.turnPositive ht)).ne')
  have I:IntervalIntegrable (slope Z) volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (spatial_slope_integrable hZ)
  apply intervalIntegral.integral_hasDerivAt_right (I.mono_set (by rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc le_rfl ht.2.le))
  · apply StronglyMeasurable.stronglyMeasurableAtFilter
    unfold slope VacuumStripMath.turnSlope black
    apply Measurable.stronglyMeasurable;fun_prop
  · exact C

def left(Z z:ℝ):ℝ:=-width Z/2+Z*arc Z (z/Z)
theorem actual_joined{Z:ℝ}(hZ:Z∈Ioo (0:ℝ) 1):
    left Z 0= -width Z/2 ∧ left Z Z=0:=by
  have A:2*Z*arc Z 1=width Z:=by simp [arc,width,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  constructor
  · simp [left,arc]
  · unfold left;rw [div_self hZ.1.ne'];linarith
theorem actual_branch_derivative{Z z:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(hz:z∈Ioo (0:ℝ) Z):
    HasDerivAt (left Z) (slope Z (z/Z)) z:=by
  have D:=(actual_arc_derivative hZ (show z/Z∈Ioo (0:ℝ) 1 from
    ⟨div_pos hz.1 hZ.1,(div_lt_one hZ.1).mpr hz.2⟩)).comp z ((hasDerivAt_id' z).div_const Z)
  apply ((D.const_mul Z).const_add (-width Z/2)).congr_deriv
  field_simp [hZ.1.ne']

theorem actual_area_split{Z t:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
    spatialArea (Z*t) (slope Z t)=slope Z t/Z^2+remRatio Z t/(Z*t)^2:=by
  have A:0<black t:=VacuumStripMath.turnPositive ht
  have B:=interior_scaled (Ioo_subset_Icc_self hZ) ht
  unfold spatialArea
  rw [actual_slope_sq hZ ht,sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one,sqrt_mul A.le]
  change (1/(sqrt (black t)*sqrt (black (Z*t))))/(Z*t)^2=(t^2/sqrt (black t)/sqrt (black (Z*t)))/Z^2+(sqrt (black t)/sqrt (black (Z*t)))/(Z*t)^2
  field_simp [hZ.1.ne',ht.1.ne',(sqrt_pos.mpr A).ne',(sqrt_pos.mpr B).ne']
  rw [sq_sqrt A.le]
  unfold black
  ring

#print axioms actual_spatial_area
#print axioms actual_momentum_constant
#print axioms actual_branch_derivative
#print axioms actual_area_split
end AdS5CFT4.Moduli.SpatialWilson
