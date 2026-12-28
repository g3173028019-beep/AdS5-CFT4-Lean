import AdS5CFT4.Localization.DefectTransverseDimReg
import Mathlib.MeasureTheory.Integral.Prod
/-! Product-measure version of the crossed-rung corner. Its simultaneous
near-mark singularity is integrable in the physical dimensional window;
the isolated singular endpoint is not silently assigned a finite
inner value. -/
noncomputable section
open Real MeasureTheory Filter Set
namespace AdS5CFT4.Localization.DefectTransverseDimReg

def cornerKernel(e:ℝ)(z:ℝ×ℝ):ℝ:=(z.1+z.2)^(e-2)
def cornerMeasure(a b:ℝ):Measure (ℝ×ℝ):=(volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 b))

theorem genuine_corner {e a b:ℝ}(E:0<e)(E1:e<1)(A:0<a)(B:0<b):
    Integrable (cornerKernel e) (cornerMeasure a b):=by
  have C:Measurable (fun z:ℝ×ℝ↦exp (log (z.1+z.2)*(e-2))):=
      (((measurable_fst.add measurable_snd).log).mul_const _).exp
  have P:∀ᵐz:ℝ×ℝ ∂cornerMeasure a b,0<z.1+z.2:=by
    unfold cornerMeasure
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u U
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v V
    change 0<u+v
    linarith [U.1,V.1]
  have H:AEStronglyMeasurable (cornerKernel e) (cornerMeasure a b):=by
    apply C.aestronglyMeasurable.congr
    filter_upwards [P] with z Z
    unfold cornerKernel
    rw [Real.rpow_def_of_pos Z]
  unfold cornerMeasure at H ⊢
  rw [integrable_prod_iff H]
  refine ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u U
    have H:ContinuousOn (fun v:ℝ↦(u+v)^(e-2)) (uIcc 0 b):=by
      apply (continuousOn_const.add continuousOn_id).rpow_const
      intro v V
      rw [uIcc_of_le B.le] at V
      exact Or.inl (by change u+v≠0;linarith [U.1,V.1])
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le B.le).mp (H.intervalIntegrable)
  · have H:Integrable (fun u:ℝ↦∫v in (0:ℝ)..b,(u+v)^(e-2)) (volume.restrict (Ioc 0 a)):=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le A.le).mp (corner_outer_integrable E E1 A B)
    apply H.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u U
    rw [intervalIntegral.integral_of_le B.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v V
    unfold cornerKernel
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith [U.1,V.1]) _)]

theorem actual_two_dimensional_corner {e a b:ℝ}(E:0<e)(E1:e<1)(A:0<a)(B:0<b):
    (∫z,cornerKernel e z ∂cornerMeasure a b)= (a^e+b^e-(a+b)^e)/(e*(1-e)):=by
  rw [←actual_corner E E1 A B]
  have H:=genuine_corner E E1 A B
  unfold cornerMeasure at H ⊢
  rw [integral_prod _ H]
  unfold corner cornerKernel
  simp_rw [intervalIntegral.integral_of_le A.le,intervalIntegral.integral_of_le B.le]
#print axioms actual_two_dimensional_corner
end AdS5CFT4.Localization.DefectTransverseDimReg
