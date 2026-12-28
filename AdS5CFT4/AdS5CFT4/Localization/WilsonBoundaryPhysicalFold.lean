import AdS5CFT4.Localization.WilsonBoundaryPhysicalMoving
import AdS5CFT4.Localization.CurvatureNotebookAngleParity
/-! The imaginary boundary phase can be read without choosing
a discontinuous complex log: an exact half-turn fold of the
bounded subtracted limit, followed by a true half-circle measure. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z z_ne z_cont)
open CuspLaurent (char char_shift)
open CurvatureNotebookBessel (z_half circle_shift_integral)
open SchurGas (circle circle_mass)

def foldPhys(s t:ℝ):ℂ:=z t^2/(z s^2-z t^2)*((physLimit t-physLimit s):ℂ)

lemma physLimit_half(t:ℝ):physLimit (t+1/2)=physLimit t:=by unfold physLimit;rw [z_half,Complex.neg_re,abs_neg]
lemma physLimit_period(t:ℝ):physLimit (t+1)=physLimit t:=by unfold physLimit z;rw [char_shift]

lemma limPhys_bound(s t:ℝ):‖limPhys s t‖≤4*π:=by
  by_cases H:z s=z t
  · simp [limPhys,kernelExt,H]
    positivity
  · have N:0<‖z s-z t‖:=norm_pos_iff.mpr (sub_ne_zero.mpr H)
    unfold limPhys kernelExt
    rw [norm_mul,norm_div,z_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    calc _≤(1/‖z s-z t‖)*(4*π*‖z t-z s‖):=mul_le_mul_of_nonneg_left (physLimit_lip t s) (by positivity)
         _=_:=by rw [norm_sub_rev (z t) (z s)];field_simp [N.ne']

lemma physLimit_meas:Measurable physLimit:=
  (continuous_const.mul ((Complex.continuous_re.comp z_cont).abs)).measurable
lemma limPhys_meas(s:ℝ):Measurable (limPhys s):=by
  have H:Measurable (fun t:ℝ=>(physLimit t:ℂ)):=Complex.continuous_ofReal.measurable.comp physLimit_meas
  unfold limPhys kernelExt
  exact (z_cont.measurable.div (measurable_const.sub z_cont.measurable)).mul (H.sub measurable_const)
lemma limPhys_period(s:ℝ):Function.Periodic (limPhys s) 1:=by
  intro t
  unfold limPhys kernelExt
  rw [physLimit_period]
  unfold z
  rw [char_shift]

lemma limPhys_int(s:ℝ):Integrable (limPhys s) circle:=
  (integrable_const (4*π:ℝ)).mono' (limPhys_meas s).aestronglyMeasurable (Eventually.of_forall (limPhys_bound s))

lemma fold_exact(s t:ℝ):foldPhys s t=(limPhys s t+limPhys s (t+1/2))/2:=by
  unfold foldPhys limPhys kernelExt
  rw [physLimit_half,z_half]
  by_cases H:z s=z t
  · have E:physLimit s=physLimit t:=by unfold physLimit;rw [H]
    simp [E,H]
  · by_cases J:z s= -z t
    · have E:physLimit s=physLimit t:=by unfold physLimit;rw [J,Complex.neg_re,abs_neg]
      simp [E]
    · have U:z s-z t≠0:=sub_ne_zero.mpr H
      have V:z s+z t≠0:=by intro E;apply J;linear_combination E
      have W:z s^2-z t^2≠0:=by rw [show z s^2-z t^2=(z s-z t)*(z s+z t) by ring];exact mul_ne_zero U V
      rw [show z s- -z t=z s+z t by ring]
      field_simp [U,V,W]
      ring

lemma fold_bound(s t:ℝ):‖foldPhys s t‖≤4*π:=by
  rw [fold_exact,norm_div,show ‖(2:ℂ)‖=2 by norm_num,div_le_iff₀ (by norm_num: (0:ℝ)<2)]
  exact (norm_add_le _ _).trans (by linarith [limPhys_bound s t,limPhys_bound s (t+1/2)])
lemma fold_meas(s:ℝ):Measurable (foldPhys s):=by
  rw [show foldPhys s=fun t=>(limPhys s t+limPhys s (t+1/2))/2 by funext t;exact fold_exact s t]
  exact ((limPhys_meas s).add ((limPhys_meas s).comp (continuous_id.add continuous_const).measurable)).div_const _
lemma fold_period(s:ℝ):Function.Periodic (foldPhys s) (1/2):=by
  intro t
  unfold foldPhys
  rw [physLimit_half,z_half,neg_sq]

lemma fold_binding(s:ℝ):(∫t,limPhys s t ∂circle)=∫t,foldPhys s t ∂circle:=by
  have C:Integrable (fun t=>limPhys s (t+1/2)) circle:=
    (integrable_const (4*π:ℝ)).mono' ((limPhys_meas s).comp (continuous_id.add continuous_const).measurable).aestronglyMeasurable
      (Eventually.of_forall (fun t=>limPhys_bound s (t+1/2)))
  simp_rw [fold_exact]
  rw [integral_div,integral_add (limPhys_int s) C,circle_shift_integral _ (limPhys_period s)]
  ring

lemma foldIm_interval(s lo hi:ℝ):IntervalIntegrable (fun t=>(foldPhys s t).im) volume lo hi:=by
  rw [intervalIntegrable_iff]
  have H:IntervalIntegrable (fun _:ℝ=>4*π) volume lo hi:=continuous_const.intervalIntegrable _ _
  apply ((intervalIntegrable_iff).1 H).mono'
  · exact (Complex.continuous_im.measurable.comp (fold_meas s)).aestronglyMeasurable
  · exact Eventually.of_forall (fun t=>by rw [Real.norm_eq_abs];exact (Complex.abs_im_le_norm _).trans (fold_bound s t))

theorem true_half_fold(s:ℝ):
    (∫t,limPhys s t ∂circle).im=
      2*∫t in (-1/4:ℝ)..1/4,(foldPhys s t).im:=by
  rw [fold_binding]
  have H:Integrable (foldPhys s) circle:=
    (integrable_const (4*π:ℝ)).mono' (fold_meas s).aestronglyMeasurable (Eventually.of_forall (fold_bound s))
  have J:(∫t,(foldPhys s t).im ∂circle)=(∫t,foldPhys s t ∂circle).im:=integral_im H
  rw [←J]
  unfold circle
  rw [←intervalIntegral.integral_of_le zero_le_one]
  have P:Function.Periodic (fun t=>(foldPhys s t).im) (1/2):=fun t=>congrArg Complex.im (fold_period s t)
  have A:=P.intervalIntegral_add_eq 0 (1/2)
  have B:=P.intervalIntegral_add_eq (-1/4) 0
  norm_num at A B
  rw [←intervalIntegral.integral_add_adjacent_intervals (foldIm_interval s 0 (1/2)) (foldIm_interval s (1/2) 1),←A,←B]
  ring

#print axioms fold_binding
#print axioms true_half_fold
end AdS5CFT4.Localization.BoundaryDressing
