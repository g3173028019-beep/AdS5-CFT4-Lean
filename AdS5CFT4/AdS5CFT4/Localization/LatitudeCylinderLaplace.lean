import AdS5CFT4.Localization.LatitudeCylinderLaplaceIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! # Rigorous single angular saddle, uniformly bounded in Fourier degree
The saddle is not a formal steepest descent. Jordan's inequality
gives an integrable uniform Gaussian bound on the actual rescaled
half-circle. The continuous extended sinc gives the pointwise limit.
-/ 
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.LatitudeCylinder
def cutoff(w:ℝ)(d:ℕ)(t:ℝ):ℝ:=(Iic (π*w)).indicator (saddle w d) t
def halfVolume:Measure ℝ:=volume.restrict (Ioi 0)
def saddleBound(t:ℝ):ℝ:=exp (-(4/π^2)*t^2)
theorem bound_integrable:Integrable saddleBound halfVolume:=
  (integrable_exp_neg_mul_sq (b:=4/π^2) (by positivity)).restrict
theorem cutoff_meas(w:ℝ)(d:ℕ):Measurable (cutoff w d):=
  (saddle_cont w d).measurable.indicator measurableSet_Iic
theorem saddle_bound{w t:ℝ}(W:0<w)(T:0≤t)(X:t≤π*w)(d:ℕ):‖saddle w d t‖≤ saddleBound t:=by
  have A:0≤t/w:=div_nonneg T W.le
  have J:|t/w|≤π:=by rw [abs_of_nonneg A];exact (div_le_iff₀ W).mpr X
  have H:=cos_le_one_sub_mul_cos_sq J
  have P:=mul_le_mul_of_nonneg_left H (show 0≤2*w^2 by positivity)
  have E:2*w^2*(1-2/π^2*(t/w)^2-1)=-(4/π^2)*t^2:=by field_simp;ring
  have Q:2*w^2*(cos (t/w)-1)≤-(4/π^2)*t^2:=by
    rw [←E]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right H _) (by positivity)
  unfold saddle saddleBound
  rw [norm_mul,norm_eq_abs,abs_of_pos (exp_pos _),norm_eq_abs]
  calc _≤exp (2*w^2*(cos (t/w)-1))*1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (exp_nonneg _)
    _≤_:=by rw [mul_one];exact exp_le_exp.mpr Q
theorem cutoff_bound{w t:ℝ}(W:0<w)(T:0<t)(d:ℕ):‖cutoff w d t‖≤ saddleBound t:=by
  unfold cutoff
  by_cases X:t≤π*w
  · rw [indicator_of_mem (show t∈Iic (π*w) from X)]
    exact saddle_bound W T.le X d
  · rw [indicator_of_notMem (show t∉Iic (π*w) from X),norm_zero]
    exact exp_nonneg _
theorem integral_cutoff{w:ℝ}(W:0<w)(d:ℕ):scaled w d=(1/π)*∫t,cutoff w d t ∂halfVolume:=by
  rw [scale_exact W]
  unfold cutoff halfVolume
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  rw [intervalIntegral.integral_of_le (mul_nonneg pi_pos.le W.le)]
  rw [show Iic (π*w) ∩ Ioi (0:ℝ)=Ioc 0 (π*w) by ext t; simp [and_comm]]
theorem exponent_exact{w:ℝ}(W:w≠0)(t:ℝ):
    2*w^2*(cos (t/w)-1)=-(t^2)*(sinc (t/(2*w)))^2:=by
  by_cases T:t=0
  · simp [T]
  · have J:t/(2*w)≠0:=div_ne_zero T (mul_ne_zero (by norm_num) W)
    rw [sinc_of_ne_zero J]
    have H:=sin_sq_eq_half_sub (t/(2*w))
    rw [show 2*(t/(2*w))=t/w by ring] at H
    rw [div_pow,H]
    field_simp <;> ring
theorem saddle_tendsto(d:ℕ)(t:ℝ):Tendsto (fun w:ℝ↦saddle w d t) atTop (𝓝 (exp (-t^2))) :=by
  have A:Tendsto (fun w:ℝ↦t/w) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul t
  have B:Tendsto (fun w:ℝ↦t/(2*w)) atTop (𝓝 0):=by
    simpa only [show ∀w:ℝ,t/(2*w)=(t/w)/2 by intro w;ring,zero_div] using A.div_const 2
  have C:Tendsto (fun w:ℝ↦sinc (t/(2*w))) atTop (𝓝 1):=by
    change Tendsto (sinc ∘ fun w:ℝ↦t/(2*w)) atTop (𝓝 1)
    rw [←sinc_zero]
    exact continuous_sinc.continuousAt.tendsto.comp B
  have D:Tendsto (fun w:ℝ↦cos ((d:ℝ)*t/w)) atTop (𝓝 1):=by
    have E:Tendsto (fun w:ℝ↦(d:ℝ)*t/w) atTop (𝓝 0):=by simpa only [mul_div_assoc,mul_zero] using A.const_mul (d:ℝ)
    change Tendsto (cos ∘ fun w:ℝ↦(d:ℝ)*t/w) atTop (𝓝 1)
    rw [←cos_zero]
    exact continuous_cos.continuousAt.tendsto.comp E
  have E:= (continuous_exp.continuousAt.tendsto.comp ((C.pow 2).const_mul (-(t^2)))).mul D
  simp only [one_pow,mul_one] at E
  apply E.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with w W
  rw [saddle,exponent_exact (show w≠0 by positivity)]
  rfl
theorem cutoff_tendsto(d:ℕ)(t:ℝ):Tendsto (fun w:ℝ↦cutoff w d t) atTop (𝓝 (exp (-t^2))):=by
  apply (saddle_tendsto d t).congr'
  filter_upwards [eventually_ge_atTop (t/π)] with w W
  rw [cutoff,indicator_of_mem (show t∈Iic (π*w) from by
    have J: t≤w*π:=(div_le_iff₀ pi_pos).mp W
    simpa [mul_comm] using J)]
theorem scaled_limit(d:ℕ):Tendsto (fun w:ℝ↦scaled w d) atTop (𝓝 (1/(2*sqrt π))):=by
  have A:Tendsto (fun w:ℝ↦∫t,cutoff w d t ∂halfVolume) atTop (𝓝 (∫t,exp (-t^2) ∂halfVolume)):=by
    apply tendsto_integral_filter_of_dominated_convergence saddleBound
    · exact Eventually.of_forall (fun w↦(cutoff_meas w d).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with w W
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
      exact cutoff_bound (show 0<w by positivity) T d
    · exact bound_integrable
    · exact Eventually.of_forall (cutoff_tendsto d)
  have B:=A.const_mul (1/π)
  have E:(∫t,exp (-t^2) ∂halfVolume)=sqrt π/2:=by
    simpa [halfVolume] using integral_gaussian_Ioi (1:ℝ)
  rw [E,show (1/π)*(sqrt π/2)=1/(2*sqrt π) by
    have P:=sq_sqrt pi_pos.le
    field_simp; nlinarith] at B
  apply B.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with w W
  exact (integral_cutoff (show 0<w by positivity) d).symm
def uniformC:ℝ:=(1/π)*∫t,saddleBound t ∂halfVolume
theorem uniform_nonneg:0≤uniformC:=by unfold uniformC;exact mul_nonneg (by positivity) (integral_nonneg (fun _↦exp_nonneg _))
theorem scaled_bound{w:ℝ}(W:0<w)(d:ℕ):‖scaled w d‖≤uniformC:=by
  rw [integral_cutoff W d,norm_mul,norm_of_nonneg (by positivity)]
  unfold uniformC
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply norm_integral_le_of_norm_le bound_integrable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t T
  exact cutoff_bound W T d
#print axioms exponent_exact
#print axioms scaled_limit
#print axioms scaled_bound
end AdS5CFT4.Localization.LatitudeCylinder
