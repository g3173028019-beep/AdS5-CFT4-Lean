import AdS5CFT4.SUSY.DetectorAbsoluteContours

/-! # Absolute detector Fubini, from uniform relative-line control -/
open Real MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.SUSY.Detector
open BetaContour FlatLimit

def A:=∫x:ℝ,‖line 2 x‖
theorem fI {m:ℕ}(h:m=1 ∨ m=2)(t:ℝ):Integrable (fun x↦fiber m t x):=by rcases h with rfl|rfl;exact (fiber_one _).1;exact fiber2_int _
theorem fiber_uniform {m:ℕ}(h:m=1 ∨ m=2)(t:ℝ):(∫x:ℝ,‖fiber m t x‖)≤A+A:=by
  have J:=((volume:Measure ℝ).measurePreserving_sub_left t).integrable_comp_of_integrable (g:=fun x:ℝ↦‖line 2 x‖) line_int.norm
  change Integrable (fun x:ℝ↦‖line 2 (t-x)‖) at J
  calc
    _ ≤ ∫x:ℝ,‖line 2 x‖+‖line 2 (t-x)‖:=integral_mono (fI h t).norm (line_int.norm.add J) (fun x↦bound _ _ h)
    _ = _:=by rw [integral_add line_int.norm J,integral_sub_left_eq_self (f:=fun x:ℝ↦‖line 2 x‖) (μ:=volume) t];rfl

theorem fc (m:ℕ):Continuous (fun w:ℝ×ℝ↦fiber m (4*w.1) w.2):=by
  have rC:Continuous rate:=by unfold rate freq;fun_prop
  have lC:Continuous (line m):=continuous_const.div (rC.pow _) (fun x↦pow_ne_zero m (rate_nz x))
  exact (lC.comp continuous_snd).mul (lC.comp ((continuous_const.mul continuous_fst).sub continuous_snd))

theorem double_integrable (v:ℝ){m:ℕ}(h:m=1 ∨ m=2):
    Integrable (fun w:ℝ×ℝ↦density m v w.1*fiber m (4*w.1) w.2):=by
  have C:Continuous (fun w:ℝ×ℝ↦density m v w.1*fiber m (4*w.1) w.2):=((density_cont m v).comp continuous_fst).mul (fc m)
  apply (integrable_prod_iff C.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun t:ℝ↦?_),?_⟩
  · change Integrable (fun x:ℝ↦density m v t*fiber m (4*t) x)
    exact (fI h (4*t)).const_mul (density m v t)
  apply ((density_int m v).norm.mul_const (A+A)).mono' C.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards with t
  change ‖∫x:ℝ,‖density m v t*fiber m (4*t) x‖‖≤‖density m v t‖*(A+A)
  rw [Real.norm_of_nonneg (integral_nonneg fun _↦norm_nonneg _)]
  simp_rw [norm_mul];rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (fiber_uniform h (4*t)) (norm_nonneg _)

#print axioms double_integrable
end AdS5CFT4.SUSY.Detector
