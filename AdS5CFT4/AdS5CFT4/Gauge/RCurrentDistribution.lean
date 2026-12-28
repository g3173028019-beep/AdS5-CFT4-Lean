import AdS5CFT4.Protected.ExtremalContactObstruction
import AdS5CFT4.Protected.RCurrentNormalization
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! # Point-split dimensional-four current distribution
Four-dimensional Euclidean volume and a true sharp subtraction of the test's
value at the origin. The difference between two finite extensions of |x|⁻⁴
is the measured S³ area times a logarithm, not an assumed contact term. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDistribution
open AdS5CFT4.Protected.Witten Real MeasureTheory Set Filter
open scoped Topology
def subtracted (a:ℝ) (φ:E4→ℝ) (x:E4):ℝ:=
  (if ‖x‖≤a then φ x-φ 0 else φ x)/‖x‖^4
def extension (a:ℝ) (φ:E4→ℝ):ℝ:=∫x:E4,subtracted a φ x

private lemma dimE:Module.finrank ℝ E4=4:=by simp [E4,E]
private lemma local_three (b:ℝ):IntegrableOn (fun x:E4=>(‖x‖^3)⁻¹) (Metric.ball 0 b):=by
  rw [integrableOn_fun_norm_addHaar (f:=fun y:ℝ=>(y^3)⁻¹) volume,dimE]
  apply (integrableOn_const (C:=(1:ℝ)) (s:=Ioo (0:ℝ) b)).congr_fun _ measurableSet_Ioo
  intro y hy
  norm_num [smul_eq_mul,ne_of_gt hy.1]

theorem extension_L1 {a:ℝ} (ha:0<a) {φ:E4→ℝ} (hs:HasCompactSupport φ) (hd:ContDiff ℝ 1 φ):
    Integrable (subtracted a φ):=by
  obtain ⟨K,hK⟩:=hd.lipschitzWith_of_hasCompactSupport hs (by decide)
  have H:=((local_three (2*a)).integrable_indicator measurableSet_ball).const_mul (K:ℝ)
  have L:Integrable (fun x:E4=>‖φ x‖/(a^4)):=(hd.continuous.integrable_of_hasCompactSupport hs).norm.div_const _
  have meas:Measurable (subtracted a φ):=by
    apply Measurable.div
    · exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
        (hd.continuous.measurable.sub measurable_const) hd.continuous.measurable
    · change Measurable (fun x:E4=>‖x‖^4);exact measurable_norm.pow_const 4
  apply (H.add L).mono' meas.aestronglyMeasurable
  filter_upwards with x
  change ‖subtracted a φ x‖≤(K:ℝ)*((Metric.ball 0 (2*a)).indicator _ x)+‖φ x‖/(a^4)
  by_cases h:‖x‖≤a
  · have mem:x∈Metric.ball (0:E4) (2*a):=by simpa using (show ‖x‖<2*a by linarith)
    rw [indicator_of_mem mem];simp only [subtracted,if_pos h,norm_div,Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 4)]
    have J:‖φ x-φ 0‖≤(K:ℝ)*‖x‖:=by simpa [dist_eq_norm] using hK.dist_le_mul x 0
    have R:0≤‖φ x‖/a^4:=by positivity
    apply le_add_of_le_of_nonneg _ R
    by_cases z:‖x‖=0
    · simp [z]
    · calc _ ≤ (K:ℝ)*‖x‖/‖x‖^4:=div_le_div_of_nonneg_right J (by positivity)
           _ = _ :=by field_simp [z]
  · have pos:0<‖x‖:=ha.trans (lt_of_not_ge h)
    have ind:0≤(Metric.ball 0 (2*a)).indicator (fun y:E4=>(‖y‖^3)⁻¹) x:=indicator_nonneg (fun _ _=>by positivity) _
    apply le_add_of_nonneg_of_le (mul_nonneg K.2 ind)
    simp only [subtracted,if_neg h,norm_div,Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 4)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (pow_le_pow_left₀ ha.le (le_of_not_ge h) 4)

def shell (a b r:ℝ):ℝ:=(Ioc a b).indicator (fun y:ℝ=>(y^4)⁻¹) r
theorem shell_area {a b:ℝ} (ha:0<a) (h:a≤b):
    (∫x:E4,shell a b ‖x‖)=2*π^2*log (b/a):=by
  rw [integral_fun_norm_addHaar (volume:Measure E4),dimE,Contact.ball4_real _ (by norm_num)]
  have pt (r:ℝ):r^(4-1:ℕ) • shell a b r=(Ioc a b).indicator (fun y:ℝ=>y⁻¹) r:=by
    by_cases m:r∈Ioc a b
    · simp only [shell,indicator_of_mem m,smul_eq_mul]
      norm_num;field_simp [(ha.trans m.1).ne']
    · simp [shell,indicator_of_notMem m]
  simp_rw [pt]
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset (show Ioc a b⊆Ioi 0 from fun y hy=>ha.trans hy.1),
    ←intervalIntegral.integral_of_le h,integral_inv_of_pos ha (ha.trans_le h)]
  norm_num [smul_eq_mul];ring

theorem contact_shift {a b:ℝ} (ha:0<a) (h:a≤b) {φ:E4→ℝ} (hs:HasCompactSupport φ) (hd:ContDiff ℝ 1 φ):
    extension a φ-extension b φ=2*π^2*log (b/a)*φ 0:=by
  rw [extension,extension,←integral_sub (extension_L1 ha hs hd) (extension_L1 (ha.trans_le h) hs hd)]
  have pt (x:E4):subtracted a φ x-subtracted b φ x=shell a b ‖x‖*φ 0:=by
    by_cases A:‖x‖≤a
    · simp [subtracted,shell,A,A.trans h,indicator,not_lt.mpr A]
    · by_cases B:‖x‖≤b
      · simp [subtracted,shell,indicator,A,B,lt_of_not_ge A,div_eq_mul_inv];ring
      · simp [subtracted,shell,indicator,A,B]
  simp_rw [pt];rw [integral_mul_const,shell_area ha h]
#print axioms extension_L1
#print axioms shell_area
#print axioms contact_shift
end AdS5CFT4.Gauge.RDistribution
