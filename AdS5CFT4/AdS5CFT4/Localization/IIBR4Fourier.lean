import AdS5CFT4.Localization.IIBR4Projector
import AdS5CFT4.Localization.IIBR4Heat
/-! # The actual unit-charge Fourier coefficient of the IIB lattice
The coefficient is a period integral before unfolding. All integer rows
are included in the sum-integral exchange; the character projector kills
all except c=±1. The even pair in the real action has twice this cosine
amplitude. -/
open Real MeasureTheory Filter Set Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.IIBR4Fourier
open IIBR4Lattice IIBR4Constant IIBR4Projector IIBR4Heat

def osc (x : ℝ) := cos (2*π*x)
def unitCharge (y : ℝ) (hy : 0<y) := ∫ x in (0:ℝ)..1,osc x*E (point x y hy)

theorem twist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω→ℝ} (h : Integrable f μ) {x : Ω→ℝ} (m : Measurable x) :
    Integrable (fun a ↦ osc (x a)*f a) μ := by
  apply h.bdd_mul (c:=1) (by apply Measurable.aestronglyMeasurable;unfold osc;fun_prop)
  exact Eventually.of_forall (fun a ↦Real.abs_cos_le_one _)
theorem twist_norm (x : ℝ) {z : ℝ} (hz : 0≤z) : ‖osc x*z‖≤z := by
  rw [norm_mul,Real.norm_eq_abs z,abs_of_nonneg hz];exact mul_le_of_le_one_left hz (abs_cos_le_one _)

theorem twist_mean {y : ℝ} (hy : 0<y) : Summable (fun c : ℤ ↦∫ t,line y c t ∂unit) := by
  have S := ((hasSum_ite_eq (0:ℤ) (y*sqrt y*(2*zeta 3))).summable).add ((int_spectrum 2 (by decide)).mul_left (2/sqrt y))
  apply S.congr;intro c;rw [←intervalIntegral.integral_of_le zero_le_one]
  by_cases hc : c=0
  · subst c;simp [c0]
  · rw [line_int hy hc];simp [hc];ring

theorem unfold_unit {y : ℝ} (hy : 0<y) : (∫ x,osc x*line y 1 x ∂unit)=y*sqrt y*(∫t : ℝ,osc t*weight y t) := by
  let f (t : ℝ) := osc t*weight y t
  have I : Integrable f := twist (integrable_weight hy) measurable_id
  have D (n : ℤ) : Integrable (fun t : ℝ ↦weight y (t+n)) unit := ((integrable_weight hy).comp_add_right (n:ℝ)).integrableOn
  have T (n : ℤ) : Integrable (fun t : ℝ ↦f (t+n)) unit := (I.comp_add_right (n:ℝ)).integrableOn
  have V := (integrable_weight hy).hasSum_intervalIntegral_comp_add_int.summable
  have K := I.hasSum_intervalIntegral_comp_add_int
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at V K
  have S : Summable (fun n : ℤ ↦∫ x,‖f (x+n)‖ ∂unit) := V.of_nonneg_of_le (fun _ ↦integral_nonneg (fun _ ↦norm_nonneg _))
    (fun n ↦integral_mono (T n).norm (D n) (fun x ↦twist_norm _ (wpos _ _)))
  have L (x : ℝ) : osc x*line y 1 x=y*sqrt y*∑' d : ℤ,f (x+d) := by
    have D (n : ℤ) : f (x+n)=osc x*weight y (x+n) := by unfold f osc;rw [show 2*π*(x+n)=2*π*x+(n:ℝ)*(2*π) by ring,Real.cos_add_int_mul_two_pi]
    simp_rw [D];rw [tsum_mul_left];unfold line periodize;simp only [Int.cast_one,one_mul];ring
  simp_rw [L];rw [integral_const_mul,←integral_tsum_of_summable_integral_norm T S,K.tsum_eq]

theorem first {y : ℝ} (hy : 0<y) : unitCharge y hy=8*π*sqrt y*K₁ (2*π*y) := by
  let src (c : ℤ) (x : ℝ) := osc x*line y c x
  have I (c : ℤ) : Integrable (src c) unit := twist (line_i hy c) measurable_id
  have S : Summable (fun c : ℤ ↦∫ x,‖src c x‖ ∂unit) := (twist_mean hy).of_nonneg_of_le
    (fun _ ↦integral_nonneg (fun _ ↦norm_nonneg _)) (fun c ↦integral_mono (I c).norm (line_i hy c) (fun x ↦twist_norm x (line_nn hy c x)))
  have D (x : ℝ) : osc x*E (point x y hy)=∑' c,src c x := by rw [split x y hy,←tsum_mul_left]
  have V (c : ℤ) (hc : c∉({1, -1}:Finset ℤ)) : ∫ x,src c x ∂unit=0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc;exact coskill hy hc.1 hc.2
  unfold unitCharge;rw [intervalIntegral.integral_of_le zero_le_one];simp_rw [D];rw [←integral_tsum_of_summable_integral_norm I S,
    tsum_eq_sum V]
  norm_num [src,row_pm];rw [unfold_unit hy,show (∫x : ℝ,osc x*weight y x)=(4*π/y)*K₁ (2*π*y) from transform hy]
  field_simp [hy.ne'] <;>ring
#print axioms first
end AdS5CFT4.Localization.IIBR4Fourier
