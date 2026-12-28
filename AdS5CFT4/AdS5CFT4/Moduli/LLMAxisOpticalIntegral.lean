import AdS5CFT4.Moduli.LLMAxisOpticalBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Quantitative true optical depth of the sharp annular comparator.
The selected central height travels through regular positive-height
LLM; each capped finite annular source has bounded integrable rate
down to height zero. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Optical
open Real Set MeasureTheory Filter
open scoped Topology Interval BigOperators

def capCut (N:ℕ):ℝ:=(sqrt (N:ℝ))⁻¹

theorem capCut_pos {N:ℕ}(Np:0<N):0<capCut N:=by unfold capCut;positivity
theorem capCut_le_one {N:ℕ}(Np:0<N):capCut N≤1:=by
  have n:1≤(N:ℝ):=by exact_mod_cast Np
  unfold capCut
  have h:1≤sqrt (N:ℝ):=by
    rw [←sqrt_one]
    exact sqrt_le_sqrt n
  exact inv_le_one_of_one_le₀ h

theorem ray_cont {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):ContinuousAt (rayRate N) y:=by
  have np:0<(N:ℝ):=by exact_mod_cast Np
  unfold rayRate lightRate blackFill increment cap
  fun_prop (disch := positivity)

theorem ray_integrable {N:ℕ}(Np:0<N){a b:ℝ}(ap:0≤a)(ab:a≤b):
    IntervalIntegrable (rayRate N) volume a b:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]
  have C:ContinuousOn (rayRate N) (Ioc a b):=fun y hy=>
    (ray_cont Np (lt_of_le_of_lt ap hy.1)).continuousWithinAt
  letI:IsFiniteMeasure (volume.restrict (Ioc a b)):=by
    exact ⟨by simp [Real.volume_Ioc]⟩
  apply (integrable_const (sqrt (N:ℝ))).mono' (C.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (ray_nonneg Np (lt_of_le_of_lt ap hy.1))]
  exact ray_cap_bound Np (lt_of_le_of_lt ap hy.1)

def outerLoss(N:ℕ)(y:ℝ):ℝ:=y/4+1/(2*(N:ℝ)*y^3)
def outerLog(y:ℝ):ℝ:=1/(2*y)

theorem outerLoss_integrable {N:ℕ}(Np:0<N){a b:ℝ}(ap:0<a)(ab:a≤b):
    IntervalIntegrable (outerLoss N) volume a b:=by
  have np:0<(N:ℝ):=by exact_mod_cast Np
  have C:ContinuousOn (outerLoss N) (Icc a b):=by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    have p:=ap.trans_le hy.1
    unfold outerLoss
    fun_prop (disch := positivity)
  exact C.intervalIntegrable_of_Icc ab

theorem outerLog_integrable {a b:ℝ}(ap:0<a)(ab:a≤b):
    IntervalIntegrable outerLog volume a b:=by
  have C:ContinuousOn outerLog (Icc a b):=by
    intro y hy
    have p:=ap.trans_le hy.1
    apply ContinuousAt.continuousWithinAt
    unfold outerLog
    fun_prop (disch := positivity)
  exact C.intervalIntegrable_of_Icc ab

theorem outerLoss_integral_le {N:ℕ}(Np:0<N):
    (∫ y in capCut N..1,outerLoss N y)≤3/8:=by
  have np:0<(N:ℝ):=by exact_mod_cast Np
  have cp:=capCut_pos Np
  have cle:=capCut_le_one Np
  let f:ℝ→ℝ:=fun y=>y^2/8-1/(4*(N:ℝ)*y^2)
  have D:∀ y∈Icc (capCut N) 1,HasDerivAt f (outerLoss N y) y:=by
    intro y hy
    have yp:=cp.trans_le hy.1
    have A:HasDerivAt (fun y:ℝ=>4*(N:ℝ)*y^2) (4*(N:ℝ)*2*y) y:=by
      convert (hasDerivAt_pow 2 y).const_mul (4*(N:ℝ)) using 1 <;>norm_num <;>ring
    have J:=((hasDerivAt_pow 2 y).div_const 8).sub
      ((hasDerivAt_const y (1:ℝ)).div A (by positivity))
    apply J.congr_deriv
    unfold outerLoss
    norm_num
    field_simp [np.ne',yp.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy=>D y (by simpa [uIcc_of_le cle] using hy)) (outerLoss_integrable Np cp cle)]
  have E:(capCut N)^2=(N:ℝ)⁻¹:=by
    rw [capCut,inv_pow,sq_sqrt (by positivity)]
  dsimp [f]
  rw [E]
  field_simp [np.ne']
  nlinarith

theorem outer_log_exact {N:ℕ}(Np:0<N):
    (∫ y in capCut N..1,outerLog y)=log (N:ℝ)/4:=by
  have cp:=capCut_pos Np
  unfold outerLog
  simp_rw [show ∀y:ℝ,1/(2*y)=(1/2)*y⁻¹ by intro y;ring]
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos cp zero_lt_one,log_div one_ne_zero cp.ne',
    log_one,zero_sub,capCut,log_inv,log_sqrt (by positivity)]
  ring

def opticalDepth(N:ℕ):ℝ:=∫y in (0:ℝ)..1,rayRate N y

theorem sharp_log_bounds {N:ℕ}(Np:0<N):
    log (N:ℝ)/4-3/8≤opticalDepth N ∧ opticalDepth N≤log (N:ℝ)/4+1:=by
  have cp:=capCut_pos Np
  have cle:=capCut_le_one Np
  have i0:=ray_integrable Np (a:=0) (b:=capCut N) le_rfl cp.le
  have i1:=ray_integrable Np cp.le cle
  have inner0:0≤∫ y in 0..capCut N,rayRate N y:=by
    apply intervalIntegral.integral_nonneg cp.le
    intro y hy
    by_cases h:y=0
    · subst y
      simp [rayRate,lightRate]
    · exact ray_nonneg Np (lt_of_le_of_ne hy.1 (Ne.symm h))
  have inner1:(∫ y in 0..capCut N,rayRate N y)≤1:=by
    have E:=intervalIntegral.integral_mono_on_of_le_Ioo cp.le i0
      (intervalIntegrable_const (c:=sqrt (N:ℝ)))
      (fun y hy=>ray_cap_bound Np hy.1)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,capCut,inv_mul_cancel₀
      (sqrt_pos.2 (by exact_mod_cast Np)).ne'] at E
    exact E
  have lower:=intervalIntegral.integral_mono_on_of_le_Ioo cle
    ((outerLog_integrable cp cle).sub (outerLoss_integrable Np cp cle))
    i1 (fun y hy=>by
      have J:=ray_loss_bound Np (cp.trans hy.1)
      unfold outerLoss outerLog
      linarith)
  rw [intervalIntegral.integral_sub (outerLog_integrable cp cle) (outerLoss_integrable Np cp cle),
    outer_log_exact Np] at lower
  have upper:=intervalIntegral.integral_mono_on_of_le_Ioo cle i1
    (outerLog_integrable cp cle) (fun y hy=>ray_half_bound Np (cp.trans hy.1))
  rw [outer_log_exact Np] at upper
  unfold opticalDepth
  rw [←intervalIntegral.integral_add_adjacent_intervals i0 i1]
  constructor <;>linarith [outerLoss_integral_le Np]

#print axioms ray_integrable
#print axioms outerLoss_integral_le
#print axioms sharp_log_bounds
end AdS5CFT4.Moduli.LLM.Optical
