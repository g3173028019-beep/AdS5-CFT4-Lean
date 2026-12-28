import AdS5CFT4.Localization.MovingBarnesUniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Strong-coupling Barnes Hessian slope from the already measured
coupling-Laplacian kernel J itself. The exact primitive of u J(xu)
is (xu)^3 K'(xu)/(16x²). Thus no new continuum approximation or
asymptotic differentiation is assumed. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.MassStrongCurvature
open MassKernel MassCurvature MassLaplacianKernel MovingBarnes

def Cbound:ℝ:=193+3*MassKernel.moment 3
theorem Cbound_nonneg:0 ≤ Cbound:=by
  unfold Cbound MassKernel.moment
  have H:0 ≤ ∑'j,1/(p j)^3:=tsum_nonneg (fun j=>div_nonneg zero_le_one (pow_nonneg (p_pos j).le 3))
  linarith

def unitMeasure:Measure ℝ:=volume.restrict (Ioc 0 1)
instance: IsFiniteMeasure unitMeasure:=by
  unfold unitMeasure
  infer_instance

theorem unit_integrable {f:ℝ→ℝ}(M:Measurable f)(B:ℝ)
    (H:∀u∈Ioc (0:ℝ) 1,|f u|≤B):Integrable f unitMeasure:=by
  apply Integrable.mono' (integrable_const B) M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u U
  exact H u U

def primitive(x u:ℝ):ℝ:=(x*u)^3*K1 (x*u)/x^2
theorem primitive_deriv{x:ℝ}(X:x≠0)(u:ℝ):
    HasDerivAt (primitive x) (16*u*J (x*u)) u:=by
  have D:HasDerivAt (fun u:ℝ=>x*u) x u:=by
    simpa using (hasDerivAt_id' u).const_mul x
  have K:HasDerivAt (fun u:ℝ=>K1 (x*u)) (K2 (x*u)*x) u:=(dK1 _).comp u D
  apply (((D.pow 3).mul K).div_const (x^2)).congr_deriv
  unfold J
  simp only [Pi.pow_apply]
  field_simp [X]
  ring

theorem unit_kernel_measurable(x:ℝ):Measurable (fun u:ℝ=>16*u*J (x*u)):=
  (measurable_const.mul measurable_id).mul (J_measurable.comp (measurable_const.mul measurable_id))
theorem unit_kernel_bound(x u:ℝ)(U:u∈Ioc (0:ℝ) 1):|16*u*J (x*u)|≤16*Cbound:=by
  have U0:0 ≤ u:=U.1.le
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(16:ℝ)*u)]
  calc
    _≤16*u*Cbound:=mul_le_mul_of_nonneg_left (J_uniform_bound _) (by positivity)
    _≤_:=by nlinarith [mul_nonneg (sub_nonneg.mpr U.2) Cbound_nonneg]

theorem slope_integral{x:ℝ}(X:x≠0):
    x*K1 x=∫u in (0:ℝ)..1,16*u*J (x*u):=by
  have L:IntervalIntegrable (fun u:ℝ=>16*u*J (x*u)) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (unit_integrable (unit_kernel_measurable x) _ (fun u U=>unit_kernel_bound x u U))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>primitive_deriv X u) L]
  unfold primitive
  simp only [mul_one,mul_zero,zero_pow (by decide : (3:ℕ)≠0),zero_mul,zero_div,sub_zero]
  field_simp [X]

theorem slope_uniform(x:ℝ):|x*K1 x|≤16*Cbound:=by
  by_cases X:x=0
  · simp [X,Cbound_nonneg]
  rw [slope_integral X,intervalIntegral.integral_of_le zero_le_one]
  change |∫u,16*u*J (x*u) ∂unitMeasure|≤16*Cbound
  calc
    _ ≤ ∫u,‖(16*u*J (x*u):ℝ)‖ ∂unitMeasure:=norm_integral_le_integral_norm _
    _ ≤ ∫u,(16*Cbound) ∂unitMeasure:=by
      apply integral_mono_ae ((unit_integrable (unit_kernel_measurable x) _ (fun u U=>unit_kernel_bound x u U)).norm)
        (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u U
      exact unit_kernel_bound x u U
    _ = _:=by simp [unitMeasure,Measure.restrict_apply_univ,Real.volume_Ioc]

theorem slope_strong:Tendsto (fun x:ℝ=>x*K1 x) atTop (𝓝 2):=by
  have H:Tendsto (fun x:ℝ=>∫u,16*u*J (x*u) ∂unitMeasure) atTop
      (𝓝 (∫u,(4*u:ℝ) ∂unitMeasure)):=by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall (fun x=>(unit_kernel_measurable x).aestronglyMeasurable)
    · exact ⟨16*Cbound,Eventually.of_forall (fun x=>by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u U
        exact unit_kernel_bound x u U)⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u U
      have A:Tendsto (fun x:ℝ=>x*u) atTop atTop:=by
        simpa [mul_comm] using (tendsto_id.const_mul_atTop U.1)
      have B:=(J_positive_infty.comp A).const_mul (16*u)
      have E:16*u*(1/4:ℝ)=4*u:=by ring
      rw [E] at B
      exact B
  have E:(∫u,(4*u:ℝ) ∂unitMeasure)=2:=by
    rw [show (∫u,(4*u:ℝ) ∂unitMeasure)=∫u in (0:ℝ)..1,4*u by
      rw [intervalIntegral.integral_of_le zero_le_one];rfl,
      intervalIntegral.integral_const_mul,integral_id]
    norm_num
  rw [E] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  rw [slope_integral X.ne',intervalIntegral.integral_of_le zero_le_one]
  rfl

#print axioms slope_integral
#print axioms slope_uniform
#print axioms slope_strong
end AdS5CFT4.Localization.MassStrongCurvature
