import AdS5CFT4.Localization.ResolventFluctIdentity
import AdS5CFT4.Localization.ResolventPlanarCurve
set_option maxHeartbeats 180000
open Real Complex MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Resolvent
open Bounded JointHermite

theorem real_cov_scaled_limit(f:ℝ→ℝ)(F:Continuous f){C:ℝ}(C0:0≤C)(H:bounded f C):
    Tendsto (fun n:ℕ↦cov n (fun x↦f (scale (n+2)*x)) (fun x↦f (scale (n+2)*x))/(n+2:ℝ)^2)
      atTop (𝓝 0):=by
  have I:Tendsto (fun n:ℕ↦(n+2:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have A:=I.const_mul (2*C*C)
  simp only [mul_zero] at A
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n↦norm_nonneg _)) _ A
  filter_upwards with n
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg _)]
  have M:Measurable (fun x↦f (scale (n+2)*x)):=F.measurable.comp (measurable_const.mul measurable_id)
  have B:=cov_abs_bound n _ _ M M C0 C0 (fun x↦H _) (fun x↦H _)
  apply (div_le_div_of_nonneg_right B (sq_nonneg _)).trans_eq
  field_simp <;> ring

theorem real_fluct_limit(f:ℝ→ℝ)(F:Continuous f){C:ℝ}(C0:0≤C)(H:bounded f C):
    Tendsto (fun n:ℕ↦realFluct n (fun x↦f (scale (n+2)*x)) (semicircle f)) atTop (𝓝 0):=by
  have A:=real_cov_scaled_limit f F C0 H
  have B:=((scaled_continuous_limit f F C0 H).sub_const (semicircle f)).pow 2
  simp only [sub_self,zero_pow (by norm_num:2≠0)] at B
  have D:=A.add B
  simp only [add_zero] at D
  apply D.congr
  intro n
  have M:Measurable (fun x↦f (scale (n+2)*x)):=F.measurable.comp (measurable_const.mul measurable_id)
  rw [real_fluct_identity n _ M C0 (fun x↦H _),actual_one n _ M C0 (fun x↦H _)]
  rfl

def complexFluct(n:ℕ)(z:ℂ):ℝ:=
  (∫x:cartan (n+2),‖empirical z x-limitR z‖^2 ∂weylMeasure (n+2))/partition (n+2)

theorem norm_split(n:ℕ)(z:ℂ)(x:cartan (n+2)):
    ‖empirical z x-limitR z‖^2=
      (traceTest (n+2) (fr (n+2) z) x/(n+2:ℝ)-semicircle (rr z))^2+
      (traceTest (n+2) (fi (n+2) z) x/(n+2:ℝ)-semicircle (ri z))^2:=by
  have ER: (empirical z x).re=traceTest (n+2) (fr (n+2) z) x/(n+2:ℝ):=by
    unfold empirical
    rw [←Complex.ofReal_natCast,Complex.div_ofReal_re,scaledTrace_re]
    push_cast;rfl
  have EI: (empirical z x).im=traceTest (n+2) (fi (n+2) z) x/(n+2:ℝ):=by
    unfold empirical
    rw [←Complex.ofReal_natCast,Complex.div_ofReal_im,scaledTrace_im]
    push_cast;rfl
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,ER,EI]
  simp [limitR,Complex.mul_re,Complex.mul_im]
  ring

theorem actual_L2_limit{z:ℂ}(H:z.im≠0):Tendsto (fun n:ℕ↦complexFluct n z) atTop (𝓝 0):=by
  have A:=real_fluct_limit (rr z) (rr_cont H) (by positivity) (rr_bound H)
  have B:=real_fluct_limit (ri z) (ri_cont H) (by positivity) (ri_bound H)
  have T:=A.add B
  simp only [add_zero] at T
  apply T.congr
  intro n
  unfold complexFluct realFluct
  simp_rw [norm_split]
  rw [integral_add (fluct_integrable n _ (fr_meas _ H) (by positivity) (fr_bound _ H) _)
    (fluct_integrable n _ (fi_meas _ H) (by positivity) (fi_bound _ H) _),add_div]
  rfl

#print axioms real_fluct_identity
#print axioms actual_L2_limit
end AdS5CFT4.Localization.Resolvent
