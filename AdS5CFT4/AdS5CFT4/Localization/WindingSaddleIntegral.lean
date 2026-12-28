import AdS5CFT4.Localization.WindingSaddleLocal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! # Actual moving contour integral and exact Gaussian limit
The bound is uniform on the *entire* contour; the missing tails on the
rescaled real line vanish by an integrable Gaussian majorant. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.HighWinding
def saddleCore (r L t : ℝ) : ℂ :=
  Complex.exp ((L:ℂ)^2*windingPhase r t)*windingAmp r t
def saddleWindow (r L : ℝ) : ℝ→ℂ :=
  (Ioc (-π*L) (π*L)).indicator (fun t ↦ saddleCore r L (t/L))
def saddleMajor (r t : ℝ) : ℝ :=
  r/(1-r)^2*Real.exp (-((1-r)/(1+r)*2/π^2)*t^2)
def saddleLimit (r t : ℝ) : ℂ :=
  ((r/(1-r)^2*Real.exp (-(windingVar r/2)*t^2):ℝ):ℂ)
theorem amp_cont {r : ℝ} (hr : 0≤r) (hr' : r<1) : Continuous (windingAmp r) := by
  unfold windingAmp
  exact (circleZ_cont r).div ((continuous_const.sub (circleZ_cont r)).pow 2)
    (fun t ↦ pow_ne_zero 2 (den_ne hr hr' t))
theorem phase_cont {r : ℝ} (hr : 0≤r) (hr' : r<1) : Continuous (windingPhase r) := by
  unfold windingPhase
  exact ((show Continuous (fun t : ℝ ↦ (1-(r:ℂ))*(Complex.exp (Complex.I*(t:ℂ))-1)) by fun_prop).div
    (continuous_const.sub (circleZ_cont r)) (den_ne hr hr')).sub (by fun_prop)
theorem core_cont {r : ℝ} (hr : 0≤r) (hr' : r<1) (L : ℝ) :
    Continuous (saddleCore r L) := by
  unfold saddleCore
  exact (Complex.continuous_exp.comp ((phase_cont hr hr').const_mul _)).mul (amp_cont hr hr')
theorem window_measurable {r : ℝ} (hr : 0≤r) (hr' : r<1) (L : ℝ) :
    Measurable (saddleWindow r L) := by
  unfold saddleWindow
  exact ((core_cont hr hr' L).comp (continuous_id.div_const L)).measurable.indicator measurableSet_Ioc
theorem window_bound {r L : ℝ} (hr : 0≤r) (hr' : r<1) (hL : 0<L) (t : ℝ) :
    ‖saddleWindow r L t‖≤saddleMajor r t := by
  unfold saddleWindow saddleMajor
  by_cases T : t∈ Ioc (-π*L) (π*L)
  · rw [indicator_of_mem T]
    have K : |t/L|≤π := by
      rw [abs_div,abs_of_pos hL,div_le_iff₀ hL]
      exact abs_le.mpr ⟨by linarith [T.1],T.2⟩
    have P := phase_gaussian hr hr' K
    have E : ((L:ℂ)^2*windingPhase r (t/L)).re ≤ -((1-r)/(1+r)*2/π^2)*t^2 := by
      rw [←Complex.ofReal_pow,Complex.re_ofReal_mul]
      calc _≤L^2*(-((1-r)/(1+r)*2/π^2)*(t/L)^2) := mul_le_mul_of_nonneg_left P (by positivity)
        _=_:=by rw [div_pow];field_simp [hL.ne']
    unfold saddleCore
    rw [norm_mul,Complex.norm_exp]
    calc _≤Real.exp (-((1-r)/(1+r)*2/π^2)*t^2)*(r/(1-r)^2) :=
          mul_le_mul (Real.exp_le_exp.mpr E) (amp_bound hr hr' _) (norm_nonneg _) (by positivity)
      _=_:=mul_comm ..
  · rw [indicator_of_notMem T,norm_zero]
    positivity
theorem major_integrable {r : ℝ} (hr : 0≤r) (hr' : r<1) : Integrable (saddleMajor r) := by
  have H : 0<(1-r)/(1+r)*2/π^2 := by positivity
  exact (integrable_exp_neg_mul_sq H).const_mul _
theorem window_point {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) :
    Tendsto (fun L : ℝ ↦ saddleWindow r L t) atTop (𝓝 (saddleLimit r t)) := by
  have P := Complex.continuous_exp.continuousAt.tendsto.comp (local_saddle hr hr' t)
  have K : Tendsto (fun L : ℝ ↦ t/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have A := (amp_cont hr hr').continuousAt.tendsto.comp K
  have E : windingAmp r 0=((r/(1-r)^2:ℝ):ℂ) := by simp [windingAmp,circleZ]
  rw [E] at A
  have H := P.mul A
  have J : Complex.exp ((-windingVar r/2*t^2:ℝ):ℂ)*((r/(1-r)^2:ℝ):ℂ)=saddleLimit r t := by
    unfold saddleLimit
    rw [←Complex.ofReal_exp,←Complex.ofReal_mul]
    congr 1;ring
  rw [J] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop ((|t|+1)/π)] with L V
  have M : |t|+1<π*L := by
    have U := (div_lt_iff₀ pi_pos).mp V
    linarith
  have U : t∈Ioc (-π*L) (π*L) := ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  simp only [saddleWindow,indicator_of_mem U,saddleCore,Function.comp_apply]
theorem saddle_limit_integral (r : ℝ) :
    (∫t : ℝ,saddleLimit r t)=((r/(1-r)^2*sqrt (π/(windingVar r/2)):ℝ):ℂ) := by
  unfold saddleLimit
  have H : (∫t : ℝ, ((r/(1-r)^2*Real.exp (-(windingVar r/2)*t^2):ℝ):ℂ)) =
      ((∫t : ℝ, r/(1-r)^2*Real.exp (-(windingVar r/2)*t^2):ℝ):ℂ) := integral_ofReal
  rw [H,integral_const_mul,integral_gaussian]
theorem scaled_integral_limit {r : ℝ} (hr : 0≤r) (hr' : r<1) :
    Tendsto (fun L : ℝ ↦ ∫t,saddleWindow r L t) atTop
      (𝓝 ((r/(1-r)^2*sqrt (π/(windingVar r/2)):ℝ):ℂ)) := by
  rw [←saddle_limit_integral]
  refine tendsto_integral_filter_of_dominated_convergence (saddleMajor r)
    (Eventually.of_forall (fun L ↦ (window_measurable hr hr' L).aestronglyMeasurable)) ?_
    (major_integrable hr hr') (Eventually.of_forall (window_point hr hr'))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
  exact Eventually.of_forall (window_bound hr hr' H)
theorem exact_rescale {r L : ℝ} (hL : 0<L) :
    (∫t,saddleWindow r L t)=(L:ℂ)*(∫t,saddleCore r L t ∂cut) := by
  unfold saddleWindow cut
  rw [integral_indicator measurableSet_Ioc,
    ←intervalIntegral.integral_of_le (by nlinarith [mul_pos pi_pos hL] : -π*L≤π*L),
    intervalIntegral.integral_comp_div _ hL.ne']
  have E : -π*L/L= -π := by field_simp
  have F : π*L/L=π := by field_simp
  rw [E,F,intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π)]
  rfl
#print axioms scaled_integral_limit
#print axioms exact_rescale
end AdS5CFT4.Localization.HighWinding
