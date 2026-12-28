import AdS5CFT4.Gauge.MassThermalBFLog
/-! Exact finite part of the BF black-brane horizon Euler solution.
The previously proved bounded difference is now integrated in its
actual pointwise endpoint limit, including the previously omitted log4. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology
def edge0(u:ℝ):ℝ:=1/(sqrt u*(1+sqrt u))
def edgePrim(u:ℝ):ℝ:=2*log (1+sqrt u)
theorem edge_pointwise {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    Tendsto (fun x=>bfKernel x u-refLayer x u) (𝓝[>] (0:ℝ)) (𝓝 (edge0 u)):=by
  have up:=hu.1
  have vp:0<1-u:=sub_pos.mpr hu.2
  have A:=sqrt_pos.2 up
  have B:=sqrt_pos.2 vp
  let g:=fun x:ℝ=>1/(sqrt u*sqrt (1-u)*sqrt (1-u+x*u))-1/(sqrt (1-u)*sqrt (1-u+x))
  have C:ContinuousAt g 0:=by unfold g;fun_prop (disch:=simp only [zero_mul,add_zero];positivity)
  have E:g 0=edge0 u:=by
    unfold g edge0
    simp only [zero_mul,add_zero]
    field_simp [A.ne',B.ne',show 0<1+sqrt u by positivity |>.ne']
    have E1:sqrt u^2=u:=sq_sqrt up.le
    have E2:sqrt (1-u)^2=1-u:=sq_sqrt vp.le
    linear_combination -E1-E2
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  unfold g
  rw [actual_BF_kernel (show 0<x from hx) hu,refLayer]
theorem edge_integrable:Integrable edge0 mu:=by
  apply powerHalf_integrable.mono' ((by unfold edge0;fun_prop : Measurable edge0)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
  have A:=sqrt_pos.2 hu.1
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold edge0;positivity)]
  unfold edge0
  rw [show (-1/2:ℝ)= -(1/2) by ring,rpow_neg hu.1.le,←sqrt_eq_rpow]
  simpa only [one_div] using (one_div_le_one_div_of_le A (by nlinarith [sq_nonneg (sqrt u)]) : 1/(sqrt u*(1+sqrt u))≤1/sqrt u)
theorem edge_primitive_jet {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt edgePrim (edge0 u) u:=by
  have A:=sqrt_pos.2 hu.1
  unfold edgePrim edge0
  have H:=((((hasDerivAt_id' u).sqrt hu.1.ne').const_add 1).log (by dsimp;positivity)).const_mul 2
  apply H.congr_deriv
  field_simp [A.ne',show 1+sqrt u≠0 by positivity]
  <;>ring
theorem exact_edge_integral:(∫u,edge0 u ∂mu)=2*log 2:=by
  have I:IntervalIntegrable edge0 volume 0 1:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    rw [←integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    exact edge_integrable
  have C:ContinuousOn edgePrim (Icc (0:ℝ) 1):=by
    exact (by unfold edgePrim;fun_prop (disch:=intro x;positivity) : Continuous edgePrim).continuousOn
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C
    (fun u hu=>edge_primitive_jet hu) I
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at E
  change (∫u,edge0 u ∂mu)=_ at E
  rw [E];norm_num [edgePrim]
theorem actual_edge_limit:
    Tendsto (fun x=>integralMode (1/2) 0 (1-x)-(∫u,refLayer x u ∂mu))
      (𝓝[>] (0:ℝ)) (𝓝 (2*log 2)):=by
  have A:∀ᶠ x:ℝ in 𝓝[>] 0,AEStronglyMeasurable (fun u=>bfKernel x u-refLayer x u) mu:=by
    apply Eventually.of_forall
    intro x
    apply ((kernel_measurable (1/2) 0 (1-x)).sub _).aestronglyMeasurable
    unfold refLayer;fun_prop
  have B:∀ᶠ x:ℝ in 𝓝[>] 0,∀ᵐu ∂mu,‖bfKernel x u-refLayer x u‖≤errorBound u:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    have P:=uniform_BF_difference (show 0<x from hx) hu
    rw [Real.norm_eq_abs,abs_of_nonneg P.1]
    exact P.2
  have P:∀ᵐu ∂mu,Tendsto (fun x=>bfKernel x u-refLayer x u) (𝓝[>] 0) (𝓝 (edge0 u)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact edge_pointwise hu
  have L:=tendsto_integral_filter_of_dominated_convergence (μ:=mu) errorBound A B errorBound_integrable P
  rw [exact_edge_integral] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  exact integral_sub (kernel_integrable (by norm_num) (by norm_num) (by linarith [show 0<x from hx]) _) (refLayer_integrable (show 0<x from hx))
#print axioms exact_edge_integral
#print axioms actual_edge_limit
end AdS5CFT4.Gauge.MassThermal
