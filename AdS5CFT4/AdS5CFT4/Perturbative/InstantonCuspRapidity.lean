import AdS5CFT4.Perturbative.InstantonCuspAngular
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Two rapidity parameters: uniform double-pole limit at fixed radii

The literal Schwinger denominator after opposite-pair ratio
coordinates is 2r cosh(x)+2q cosh(y), where positive r,q are the
geometric means of the original positive parameters. Scale x,y by
a=−ε>0. The rescaled angular integral is trapped between two
exact multiples of the independently integrated cone kernel.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InstantonCusp
open Real Set MeasureTheory Filter
open scoped Topology

def sumT (r q : ℝ) (p : Plane) :=
  r*(exp p.1+exp (-p.1))+q*(exp p.2+exp (-p.2))

def rawDensity (a r q : ℝ) (p : Plane) :=
  exp (-2*a*log (sumT r q p))

def scaledDensity (a r q : ℝ) (p : Plane) :=
  rawDensity a r q (a⁻¹ • p)

def rawAngle (a r q : ℝ) := ∫ p,rawDensity a r q p ∂planeMeasure
def scaledAngle (a r q : ℝ) := ∫ p,scaledDensity a r q p ∂planeMeasure

def radiusFactor (a c : ℝ) := exp (-2*a*log c)

theorem sumT_pos {r q : ℝ} (hr : 0<r) (hq : 0<q) (p : Plane) :
    0<sumT r q p := by unfold sumT;positivity

theorem sumT_scaled (a r q : ℝ) (p : Plane) :
    sumT r q (a⁻¹ • p)=r*(exp (p.1/a)+exp (-p.1/a))+
      q*(exp (p.2/a)+exp (-p.2/a)) := by
  simp [sumT,div_eq_mul_inv,mul_comm,mul_neg]

theorem exp_abs_lower {a : ℝ} (ha : 0<a) (x : ℝ) :
    exp (|x| / a)≤exp (x/a)+exp (-x/a) := by
  rcases le_total 0 x with H|H
  · rw [abs_of_nonneg H]
    linarith [exp_pos (-x/a)]
  · rw [abs_of_nonpos H]
    linarith [exp_pos (x/a)]

theorem exp_pair_upper {a M x : ℝ} (ha : 0<a) (H : |x|≤M) :
    exp (x/a)+exp (-x/a)≤2*exp (M/a) := by
  have P := exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self x).trans H) ha.le)
  have Q := exp_le_exp.mpr (div_le_div_of_nonneg_right ((neg_le_abs x).trans H) ha.le)
  linarith

theorem scaled_sum_bounds {a r q : ℝ} (ha : 0<a) (hr : 0<r) (hq : 0<q) (p : Plane) :
    min r q*exp (max |p.1| |p.2| / a) ≤ sumT r q (a⁻¹ • p) ∧
    sumT r q (a⁻¹ • p)≤2*(r+q)*exp (max |p.1| |p.2| / a) := by
  rw [sumT_scaled]
  constructor
  · rcases le_total |p.1| |p.2| with H|H
    · rw [max_eq_right H]
      calc
        _ ≤ q*exp (|p.2| / a) := mul_le_mul_of_nonneg_right (min_le_right r q) (exp_pos _).le
        _ ≤ q*(exp (p.2/a)+exp (-p.2/a)) := mul_le_mul_of_nonneg_left (exp_abs_lower ha _) hq.le
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left H]
      calc
        _ ≤ r*exp (|p.1| / a) := mul_le_mul_of_nonneg_right (min_le_left r q) (exp_pos _).le
        _ ≤ r*(exp (p.1/a)+exp (-p.1/a)) := mul_le_mul_of_nonneg_left (exp_abs_lower ha _) hr.le
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have P := mul_le_mul_of_nonneg_left (exp_pair_upper ha (le_max_left |p.1| |p.2|)) hr.le
    have Q := mul_le_mul_of_nonneg_left (exp_pair_upper ha (le_max_right |p.1| |p.2|)) hq.le
    linarith

theorem radiusFactor_mul_cone {a c : ℝ} (ha : 0<a) (hc : 0<c) (p : Plane) :
    exp (-2*a*log (c*exp (max |p.1| |p.2| / a)))=
      radiusFactor a c*coneWeight p := by
  rw [log_mul hc.ne' (exp_pos _).ne',log_exp,radiusFactor,coneWeight,←exp_add]
  congr 1
  field_simp [ha.ne'] <;>ring

theorem scaled_density_bounds {a r q : ℝ} (ha : 0<a) (hr : 0<r) (hq : 0<q) (p : Plane) :
    radiusFactor a (2*(r+q))*coneWeight p≤scaledDensity a r q p ∧
      scaledDensity a r q p≤radiusFactor a (min r q)*coneWeight p := by
  obtain ⟨L,U⟩:=scaled_sum_bounds ha hr hq p
  constructor
  · rw [←radiusFactor_mul_cone ha (by positivity)]
    unfold scaledDensity rawDensity
    apply exp_le_exp.mpr
    have E := Real.log_le_log (sumT_pos hr hq _) U
    exact mul_le_mul_of_nonpos_left E (by linarith)
  · rw [←radiusFactor_mul_cone ha (lt_min hr hq)]
    unfold scaledDensity rawDensity
    apply exp_le_exp.mpr
    have E := Real.log_le_log (mul_pos (lt_min hr hq) (exp_pos _)) L
    exact mul_le_mul_of_nonpos_left E (by linarith)

theorem scaled_density_measurable (a r q : ℝ) : Measurable (scaledDensity a r q) := by
  unfold scaledDensity rawDensity sumT
  fun_prop

theorem scaled_density_L1 {a r q : ℝ} (ha : 0<a) (hr : 0<r) (hq : 0<q) :
    Integrable (scaledDensity a r q) planeMeasure := by
  apply (cone_L1.const_mul (radiusFactor a (min r q))).mono'
  · exact (scaled_density_measurable a r q).aestronglyMeasurable
  · exact Eventually.of_forall (fun p=>by
      have P : 0<scaledDensity a r q p := by unfold scaledDensity rawDensity;exact exp_pos _
      rw [Real.norm_eq_abs,abs_of_pos P]
      exact (scaled_density_bounds ha hr hq p).2)

theorem angular_bounds {a r q : ℝ} (ha : 0<a) (hr : 0<r) (hq : 0<q) :
    2*radiusFactor a (2*(r+q))≤scaledAngle a r q ∧
    scaledAngle a r q≤2*radiusFactor a (min r q) := by
  have I:=scaled_density_L1 ha hr hq
  have L:=integral_mono_ae (cone_L1.const_mul (radiusFactor a (2*(r+q)))) I
    (Eventually.of_forall (fun p=>(scaled_density_bounds ha hr hq p).1))
  have U:=integral_mono_ae I (cone_L1.const_mul (radiusFactor a (min r q)))
    (Eventually.of_forall (fun p=>(scaled_density_bounds ha hr hq p).2))
  rw [integral_const_mul,cone_mass,mul_comm] at L U
  exact ⟨L,U⟩

abbrev rightZero : Filter ℝ := 𝓝[>] (0:ℝ)

theorem radiusFactor_lim (c : ℝ) :
    Tendsto (fun a=>2*radiusFactor a c) rightZero (𝓝 2) := by
  have I : Tendsto (fun a:ℝ=>a) rightZero (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have L : Tendsto (fun a:ℝ=>(-2)*a*log c) rightZero (𝓝 0) := by
    simpa using (I.const_mul (-2)).mul_const (log c)
  have E := Real.continuous_exp.continuousAt.tendsto.comp L
  simpa [radiusFactor,Function.comp_def] using E.const_mul 2

theorem angular_limit {r q : ℝ} (hr : 0<r) (hq : 0<q) :
    Tendsto (fun a=>scaledAngle a r q) rightZero (𝓝 2) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (radiusFactor_lim (2*(r+q)))
    (radiusFactor_lim (min r q))
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (angular_bounds ha hr hq).1
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (angular_bounds ha hr hq).2

theorem exact_angular_scaling {a : ℝ} (ha : 0<a) (r q : ℝ) :
    scaledAngle a r q=a^2*rawAngle a r q := by
  have E := Measure.integral_comp_inv_smul_of_nonneg (μ:=planeMeasure)
    (rawDensity a r q) ha.le
  simpa [scaledAngle,rawAngle,scaledDensity,Module.finrank_prod,Module.finrank_self,smul_eq_mul] using E

theorem actual_raw_angular_L1 {a r q : ℝ} (ha : 0<a) (hr : 0<r) (hq : 0<q) :
    Integrable (rawDensity a r q) planeMeasure := by
  exact (integrable_comp_smul_iff planeMeasure (rawDensity a r q)
    (inv_ne_zero ha.ne')).mp (scaled_density_L1 ha hr hq)

#print axioms angular_limit
#print axioms exact_angular_scaling
#print axioms actual_raw_angular_L1
end AdS5CFT4.Perturbative.InstantonCusp
