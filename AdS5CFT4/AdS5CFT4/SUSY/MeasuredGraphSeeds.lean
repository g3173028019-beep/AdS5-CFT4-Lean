import AdS5CFT4.SUSY.PositiveGraphCharts
import AdS5CFT4.SUSY.GraphCovariance
import AdS5CFT4.SUSY.BoxSquarePeriod

/-! # Genuine Euclidean graph seeds for all three external orderings
Their two-dimensional absolute-integrability receipts come from the
original Feynman parameters, not from an assumed graph symmetry. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.SUSY.SeedGraphs
open Ladder BoxSquared IntegratedFrame BoxPeriod
open Localization.BoxAngular Localization.BoxRadial Localization.BoxParameter Localization.MassKernel

def ladderSeed (u v:ℝ) := u⁻¹*UDtwo u⁻¹ (v/u)
def UDbox (u v:ℝ) := ∫t,(-log v-2*log t)/(1+(u-1-v)*t+v*t^2) ∂μ
def squareSeed (u v:ℝ) := u*(UDbox u v)^2

theorem ud_m : MGraph UDtwo := by
  have H:Measurable (fun z:(ℝ×ℝ)×ℝ↦-(log z.2)*(log (z.1.2/z.1.1)+log z.2)*(log (z.1.2/z.1.1)+2*log z.2)/
    (2*(z.1.2*z.2^2+(1-z.1.1-z.1.2)*z.2+z.1.1))) := by fun_prop
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
attribute [local irreducible] UDtwo
theorem lm : MGraph ladderSeed := meas_sw (meas_iv (meas_sw ud_m))
theorem bm : MGraph UDbox := by
  have H:Measurable (fun z:(ℝ×ℝ)×ℝ↦(-log z.1.2-2*log z.2)/(1+(z.1.1-1-z.1.2)*z.2+z.1.2*z.2^2)) := by fun_prop
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
theorem sm : MGraph squareSeed := measurable_fst.mul (bm.pow_const 2)

theorem bchart (r θ:ℝ) : UDbox (D r θ) (r^2)=smallBox r θ := by
  unfold UDbox smallBox;apply integral_congr_ae;apply ae_of_all;intro t
  unfold param D;rw [log_pow];ring_nf
theorem lg (r θ:ℝ) (R:0<r) (h:θ∈Ioo (0:ℝ) π) : ang ladderSeed r θ=weight r θ*box₂ r θ := by
  unfold ang ladderSeed weight;rw [crossed_chart R h.1 h.2]
theorem sg (r θ:ℝ) (h:θ∈Ioo (0:ℝ) π) : ang squareSeed r θ=r*sin θ^2*(smallBox r θ)^2 := by
  rw [ang,squareSeed,bchart];field_simp [(dpos h.1 h.2 r).ne']

theorem ladder_good : good ladderSeed := by
  apply from_positive_chart (meas_pair lm) (fun r θ↦weight r θ*box₂ r θ) (fun r R θ h↦lg r θ R h)
  · intro r hr θ ht
    have R:=hr.1
    have W:0≤weight r θ := by unfold weight;exact div_nonneg (mul_nonneg R.le (sq_nonneg _)) (dpos ht.1 ht.2 r).le
    apply mul_nonneg W;apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t h
    have LR:=log_neg R hr.2;have LT:=log_neg h.1 h.2
    change 0≤numerator r t/D (r*t) θ
    unfold numerator;exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (dpos ht.1 ht.2 _).le
  · intro r hr
    have I:Integrable (fun θ↦∫t,Ladder.j r (numerator r) θ t ∂μ) angles :=
      (joint hr (numerator r) (by unfold numerator;fun_prop) (numerator_int r)).integral_prod_left
    apply I.congr;apply ae_of_all;intro θ
    change (∫t,weight r θ*(numerator r t/D (r*t) θ) ∂μ)=weight r θ*box₂ r θ
    rw [integral_const_mul];rfl
  · exact interior_integrable
  · intro r hr θ ht
    rw [kelvin₂ ht.1 ht.2 hr,weight_inv (zero_lt_one.trans_le hr).ne'];ring

theorem square_good : good squareSeed := by
  apply from_positive_chart (meas_pair sm) (fun r θ↦r*sin θ^2*(smallBox r θ)^2) (fun r _ θ h↦sg r θ h)
  · intro r hr θ _;exact mul_nonneg (mul_nonneg hr.1.le (sq_nonneg _)) (sq_nonneg _)
  · intro r hr
    have I : Integrable (fun θ↦∫x,sj r θ x ∂μ2) angles := (joint_s hr).integral_prod_left
    exact I.congr (ae_of_all _ (fun θ↦(jacob r θ).symm))
  · by_contra B;have h:=inside
    change ¬Integrable (sslice) μ at B;rw [integral_undef B] at h;linarith only [h,mul_pos pi_pos pos_ζ]
  · intro r hr θ ht
    have P:0<r:=zero_lt_one.trans_le hr
    rw [kelvin ht.1 ht.2 hr];field_simp

theorem ladder_measured : iTwo (dressing ladderSeed) = -40*moment 5 := by
  rw [←crossed_ladder_period];apply congrArg iTwo;funext r θ;unfold dressing ladderSeed crossed;ring
theorem square_measured : iTwo (dressing squareSeed) = -40*moment 5 := by
  rw [←measured_square];apply congrArg iTwo;funext r θ;unfold dressing squareSeed squareGraph;rw [bchart]

#print axioms ladder_good
#print axioms square_good
end AdS5CFT4.SUSY.SeedGraphs
