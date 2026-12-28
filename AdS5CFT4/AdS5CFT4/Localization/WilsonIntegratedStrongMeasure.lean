import AdS5CFT4.Localization.WilsonIntegratedStrongEndpoints
/-! True integrability at the two improper endpoints follows
from the nonnegative actual derivative of the primitive with
its continuous extension. Evaluate the original double integral,
including the singular point (r,η)=(1,1), in the genuine product
Lebesgue measure. No dropping cutoff terms. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonIntegratedStrong

def extPrim:ℝ→ℝ:=Function.update (Function.update prim 0 0) 1 1
theorem extPrim_jet{r:ℝ}(R:r∈Ioo (0:ℝ) 1):HasDerivAt extPrim (radialRead r) r:=by
  apply (prim_jet R).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds R.1 R.2] with s S
  simp [extPrim,S.1.ne',S.2.ne]
theorem extPrim_cont:ContinuousOn extPrim (Icc (0:ℝ) 1):=by
  unfold extPrim
  rw [continuousOn_update_iff,continuousOn_update_iff,Icc_sdiff_right,Ico_sdiff_left]
  refine ⟨⟨fun r R↦(prim_jet R).continuousAt.continuousWithinAt,?_⟩,?_⟩
  · intro _
    exact prim_zero.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  · intro _
    refine (prim_one.congr' ?_).mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r R
    simp [R.1.ne']
theorem read_L1:IntervalIntegrable radialRead volume 0 1:=by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g:=extPrim)
  · rw [uIcc_of_le zero_le_one]
    exact extPrim_cont
  · simpa only [min_eq_left zero_le_one,max_eq_right zero_le_one] using
      (fun r R↦extPrim_jet R:∀ r∈Ioo (0:ℝ) 1,HasDerivAt extPrim (radialRead r) r)
  · simpa only [radialRead,min_eq_left zero_le_one,max_eq_right zero_le_one] using
      (fun r R↦angular_readout_nonneg R:∀ r∈Ioo (0:ℝ) 1,0≤radialRead r)
theorem actual_radial_integral:∫r in (0:ℝ)..1,radialRead r=1:=by
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one (fun r R↦prim_jet R) read_L1 prim_zero prim_one
theorem actual_double:∫r in (0:ℝ)..1,∫eta in (-1:ℝ)..1,kernel r eta=1:=by
  calc
    _ = ∫r in (0:ℝ)..1,radialRead r := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro r R
      exact angular_kernel R
    _ = 1 := actual_radial_integral

abbrev rMeasure:Measure ℝ:=volume.restrict (Ioo (0:ℝ) 1)
abbrev etaMeasure:Measure ℝ:=volume.restrict (Ioc (-1:ℝ) 1)
lemma kernel_meas:Measurable (fun p:ℝ×ℝ↦kernel p.1 p.2):=by
  unfold kernel radial numerator angularDen
  fun_prop
lemma kernel_angular_L1{r:ℝ}(R:r∈Ioo (0:ℝ) 1):Integrable (kernel r) etaMeasure:=by
  change IntegrableOn (kernel r) (Ioc (-1:ℝ) 1)
  rw [←intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ)≤1)]
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)]
  unfold kernel
  have H:Continuous (angularDen r):=by unfold angularDen;fun_prop
  exact continuousOn_const.div H.continuousOn (fun eta E↦(den_pos R E).ne')
theorem kernel_product_L1:Integrable (fun p:ℝ×ℝ↦kernel p.1 p.2) (rMeasure.prod etaMeasure):=by
  apply (integrable_prod_iff kernel_meas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r R
    exact kernel_angular_L1 R
  · have I:Integrable radialRead rMeasure:=by
      unfold rMeasure
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp read_L1).mono_set Ioo_subset_Ioc_self
    refine I.congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r R
    rw [radialRead,←angular_kernel R,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with eta E
    rw [Real.norm_eq_abs]
    exact (abs_of_nonneg (show 0≤kernel r eta from div_nonneg (radial_nonneg R) (den_pos R (Ioc_subset_Icc_self E)).le)).symm
theorem product_integral:∫p:ℝ×ℝ,kernel p.1 p.2 ∂(rMeasure.prod etaMeasure)=1:=by
  rw [integral_prod _ kernel_product_L1]
  unfold rMeasure etaMeasure
  simp_rw [←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  exact actual_double
/-- Actual supplied bootstrap shape times its supersymmetric Ward
measure (the physical derivations are inputs from Eq.4.9/5.12). -/
def Fhat(l r eta:ℝ):ℝ:=
  l/(64*π^4)*(r^2-r^6+4*r^4*log r)/((r^2-1)^3*angularDen r eta)
def weighted(l r eta:ℝ):ℝ:=128*π^4*((r^2-1)/(4*r^2))*Fhat l r eta
theorem physical_density(l:ℝ){r eta:ℝ}(R:r∈Ioo (0:ℝ) 1)(E:eta∈Icc (-1:ℝ) 1):
    weighted l r eta=l/2*kernel r eta:=by
  unfold weighted Fhat kernel radial numerator
  have D:r^2-1≠0:=by linarith [omSq_pos R]
  have H:=den_pos R E
  field_simp [pi_ne_zero,R.1.ne',D,H.ne',(omSq_pos R).ne']
  <;>ring
theorem leading_integrated(l:ℝ):∫p:ℝ×ℝ,weighted l p.1 p.2 ∂(rMeasure.prod etaMeasure)=l/2:=by
  have aE:∀ᵐ p:ℝ×ℝ ∂(rMeasure.prod etaMeasure),weighted l p.1 p.2=l/2*kernel p.1 p.2:=by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r R
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with eta E
      exact physical_density l R (Ioc_subset_Icc_self E)
    · exact measurableSet_eq_fun (by unfold weighted Fhat angularDen;fun_prop) (kernel_meas.const_mul _)
  rw [integral_congr_ae aE,integral_const_mul,product_integral,mul_one]
#print axioms actual_double
#print axioms kernel_product_L1
#print axioms leading_integrated
end AdS5CFT4.Localization.WilsonIntegratedStrong
