import AdS5CFT4.Perturbative.InstantonCuspPairChart
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The true radial integral controls the two-rapidity pole uniformly

After scaling both rapidities, their angular mass is squeezed at
every positive radius. The upper bound is dominated on 0<a≤1/2
by an actual radial Gamma density with at worst one inverse radius
in either pair. This supplies a uniform Bochner convergence theorem
for the full positive Schwinger integral, not a pointwise-only limit.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InstantonCusp
open Real Set MeasureTheory Filter
open scoped Topology

abbrev ray : Measure ℝ := volume.restrict (Ioi (0:ℝ))
abbrev radialMeasure : Measure Plane := ray.prod ray

theorem rayPositive : ∀ᵐ r ∂ray,0<r := ae_restrict_mem measurableSet_Ioi

theorem radiiPositive : ∀ᵐ z ∂radialMeasure,0<z.1 ∧ 0<z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards [rayPositive] with r hr
  filter_upwards [rayPositive] with q hq
  exact ⟨hr,hq⟩

theorem inverse_radial_relation {p S r : ℝ} (hS : 0<S) (hr : 0<r) :
    radial p S r*r⁻¹=S^(1/2:ℝ)*radial (p-1/2) S r := by
  have E : S^p=S^(1/2:ℝ)*S^(p-1/2) := by
    rw [←Real.rpow_add hS];congr 1 <;>ring
  have F : r^(2*p-1)=r^(2*(p-1/2)-1)*r := by
    calc
      _=r^((2*(p-1/2)-1)+1) := by congr 1 <;>ring
      _=_ := by rw [Real.rpow_add hr,Real.rpow_one]
  simp only [radial,E,F]
  field_simp [hr.ne'] <;>ring

def radialEnvelope (p S r : ℝ) := radial p S r*(1+r⁻¹)

theorem inverse_radial_L1 {p S : ℝ} (hp : 1/2<p) (hS : 0<S) :
    IntegrableOn (fun r=>radial p S r*r⁻¹) (Ioi (0:ℝ)) := by
  apply ((radial_L1 (show 0<p-1/2 by linarith) hS).const_mul (S^(1/2:ℝ))).congr
  exact rayPositive.mono (fun _ hr=>(inverse_radial_relation hS hr).symm)

theorem envelope_L1 {p S : ℝ} (hp : 1/2<p) (hS : 0<S) :
    IntegrableOn (radialEnvelope p S) (Ioi (0:ℝ)) := by
  apply ((radial_L1 (show 0<p by linarith) hS).add (inverse_radial_L1 hp hS)).congr
  exact Eventually.of_forall (fun r=>by unfold radialEnvelope; simp only [Pi.add_apply];ring)

theorem radius_factor_bound {a c : ℝ} (ha : 0<a) (hhalf : a≤1/2) (hc : 0<c) :
    radiusFactor a c≤1+c⁻¹ := by
  by_cases H : 1≤c
  · have L : 0≤log c := log_nonneg H
    have B : -2*a*log c≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) L
    have E:=exp_le_exp.mpr B
    unfold radiusFactor
    rw [exp_zero] at E
    exact E.trans (by linarith [inv_pos.mpr hc])
  · have L : log c≤0 := log_nonpos hc.le (le_of_lt (lt_of_not_ge H))
    have B : -2*a*log c≤ -log c := by
      nlinarith [mul_nonneg (show 0≤1-2*a by linarith) (neg_nonneg.mpr L)]
    have E:=exp_le_exp.mpr B
    rw [exp_neg,exp_log hc] at E
    exact E.trans (by linarith)

theorem min_radius_bound {a r q : ℝ} (ha : 0<a) (hhalf : a≤1/2)
    (hr : 0<r) (hq : 0<q) :
    radiusFactor a (min r q)≤(1+r⁻¹)*(1+q⁻¹) := by
  have R : 0≤r⁻¹ := inv_nonneg.mpr hr.le
  have Q : 0≤q⁻¹ := inv_nonneg.mpr hq.le
  rcases min_choice r q with H|H
  · rw [H]
    exact (radius_factor_bound ha hhalf hr).trans
      (by nlinarith [mul_nonneg R Q])
  · rw [H]
    exact (radius_factor_bound ha hhalf hq).trans
      (by nlinarith [mul_nonneg R Q])

theorem angle_nonneg (a r q : ℝ) : 0≤scaledAngle a r q := by
  unfold scaledAngle
  apply integral_nonneg
  intro p
  unfold scaledDensity rawDensity
  positivity

theorem angle_measurable (a : ℝ) : Measurable (fun z:Plane=>scaledAngle a z.1 z.2) := by
  have E : Measurable (fun v : Plane×Plane=>scaledDensity a v.1.1 v.1.2 v.2) := by
    unfold scaledDensity rawDensity sumT
    fun_prop
  exact E.stronglyMeasurable.integral_prod_right'.measurable

def fullScaled (a p q S T : ℝ) (z : Plane) :=
  radial p S z.1*radial q T z.2*scaledAngle a z.1 z.2

def fullRaw (a p q S T : ℝ) (z : Plane) :=
  radial p S z.1*radial q T z.2*rawAngle a z.1 z.2

def majorant (p q S T : ℝ) (z : Plane) :=
  2*(radialEnvelope p S z.1*radialEnvelope q T z.2)

theorem majorant_L1 {p q S T : ℝ} (hp : 1/2<p) (hq : 1/2<q)
    (hS : 0<S) (hT : 0<T) : Integrable (majorant p q S T) radialMeasure :=
  ((envelope_L1 hp hS).mul_prod (envelope_L1 hq hT)).const_mul 2

theorem fullScaled_measurable (a p q S T : ℝ) :
    Measurable (fullScaled a p q S T) := by
  have E : Measurable (fun z:Plane=>radial p S z.1*radial q T z.2) := by
    unfold radial;fun_prop
  exact E.mul (angle_measurable a)

theorem fullScaled_bound {a p q S T : ℝ} (ha : 0<a) (hhalf : a≤1/2)
    (hS : 0<S) (hT : 0<T) (z : Plane) (hr : 0<z.1) (hq : 0<z.2) :
    ‖fullScaled a p q S T z‖≤majorant p q S T z := by
  have P:=radial_nonneg (p:=p) hS hr
  have Q:=radial_nonneg (p:=q) hT hq
  have V : 0≤fullScaled a p q S T z := mul_nonneg (mul_nonneg P Q) (angle_nonneg a _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg V]
  unfold fullScaled majorant radialEnvelope
  calc
    _ ≤ radial p S z.1*radial q T z.2*(2*radiusFactor a (min z.1 z.2)) :=
      mul_le_mul_of_nonneg_left (angular_bounds ha hr hq).2 (mul_nonneg P Q)
    _ ≤ radial p S z.1*radial q T z.2*(2*((1+z.1⁻¹)*(1+z.2⁻¹))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_radius_bound ha hhalf hr hq) (by norm_num))
        (mul_nonneg P Q)
    _ = _ := by ring

theorem fullScaled_L1 {a p q S T : ℝ} (ha : 0<a) (hhalf : a≤1/2)
    (hp : 1/2<p) (hq : 1/2<q) (hS : 0<S) (hT : 0<T) :
    Integrable (fullScaled a p q S T) radialMeasure := by
  apply (majorant_L1 hp hq hS hT).mono' (fullScaled_measurable _ _ _ _ _).aestronglyMeasurable
  exact radiiPositive.mono (fun z hz=>fullScaled_bound ha hhalf hS hT z hz.1 hz.2)

theorem fullScaled_limit {p q S T : ℝ} (hp : 1/2<p) (hq : 1/2<q)
    (hS : 0<S) (hT : 0<T) :
    Tendsto (fun a=>∫ z,fullScaled a p q S T z ∂radialMeasure)
      rightZero (𝓝 (2*Gamma p*Gamma q)) := by
  have E : (∫ z : Plane,2*(radial p S z.1*radial q T z.2) ∂radialMeasure)=2*Gamma p*Gamma q := by
    rw [integral_const_mul,integral_prod_mul,radial_mass (by linarith : 0<p) hS,
      radial_mass (by linarith : 0<q) hT]
    ring
  rw [←E]
  refine tendsto_integral_filter_of_dominated_convergence (majorant p q S T)
    (Eventually.of_forall (fun a=>(fullScaled_measurable a p q S T).aestronglyMeasurable))
    ?_ (majorant_L1 hp hq hS hT) ?_
  · have I : Tendsto (fun a:ℝ=>a) rightZero (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,I.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with a ha ha'
    exact radiiPositive.mono (fun z hz=>fullScaled_bound ha ha'.le hS hT z hz.1 hz.2)
  · filter_upwards [radiiPositive] with z hz
    have H := (angular_limit hz.1 hz.2).const_mul (radial p S z.1*radial q T z.2)
    simpa [fullScaled,mul_comm] using H

theorem exact_radial_angular_scaling {a : ℝ} (ha : 0<a) (p q S T : ℝ) :
    (∫ z,fullScaled a p q S T z ∂radialMeasure)=
      a^2*(∫ z,fullRaw a p q S T z ∂radialMeasure) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z=>by
    unfold fullScaled fullRaw
    rw [exact_angular_scaling ha]
    ring)

theorem actual_fullRaw_L1 {a p q S T : ℝ} (ha : 0<a) (hhalf : a≤1/2)
    (hp : 1/2<p) (hq : 1/2<q) (hS : 0<S) (hT : 0<T) :
    Integrable (fullRaw a p q S T) radialMeasure := by
  apply ((fullScaled_L1 ha hhalf hp hq hS hT).const_mul (a^2)⁻¹).congr
  exact Eventually.of_forall (fun z=>by
    unfold fullScaled fullRaw
    dsimp only
    rw [exact_angular_scaling ha]
    field_simp [ha.ne'] <;>ring)

theorem actual_raw_double_pole {p q S T : ℝ} (hp : 1/2<p) (hq : 1/2<q)
    (hS : 0<S) (hT : 0<T) :
    Tendsto (fun a=>a^2*(∫ z,fullRaw a p q S T z ∂radialMeasure))
      rightZero (𝓝 (2*Gamma p*Gamma q)) := by
  apply (fullScaled_limit hp hq hS hT).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact exact_radial_angular_scaling ha p q S T

#print axioms fullScaled_limit
#print axioms actual_raw_double_pole
end AdS5CFT4.Perturbative.InstantonCusp
