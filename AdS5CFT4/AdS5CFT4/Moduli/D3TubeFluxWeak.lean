import AdS5CFT4.Moduli.D3TubeFluxKernel
import AdS5CFT4.Protected.RS5SourceRecovery
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.D3TubeFlux
open Real Filter MeasureTheory AdS5CFT4.Protected.Witten
open scoped Topology
abbrev P:=boundaryPeak 3
theorem P_symm(z:ℝ)(p x:E4):P z p x=P z x p:=by
  unfold P boundaryPeak scalarBulkKernel;rw [dist_comm p x]
theorem P_nonneg{z:ℝ}(zp:0<z)(p x:E4):0≤P z p x:=by
  rw [show P z p x=boundaryPeak 3 z p x by rfl,←actual_peak p x zp]
  apply mul_nonneg_of_nonpos_of_nonpos
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · unfold Gz;exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (den_pos p x zp).le _)
theorem P_joint{z:ℝ}(zp:0<z):Continuous (fun a:E4×E4=>P z a.1 a.2):=by
  have D:Continuous (fun a:E4×E4=>den a.1 a.2 z):=by unfold den;fun_prop
  have F:Continuous (fun a:E4×E4=>Gz a.1 a.2 z):=continuous_const.div (D.pow 3) (fun a=>by change (den a.1 a.2 z)^3≠0;exact pow_ne_zero 3 (den_pos a.1 a.2 zp).ne')
  change Continuous (fun a:E4×E4=>boundaryPeak 3 z a.1 a.2)
  simp_rw [←actual_peak _ _ zp]
  exact continuous_const.mul F
theorem P_mass{z:ℝ}(zp:0<z)(p:E4):(∫x,P z p x)=1:=boundaryPeak_integral (d:=3) (by norm_num) zp p
theorem P_int{z:ℝ}(zp:0<z)(p:E4):Integrable (P z p):=Integrable.of_integral_ne_zero (by rw [P_mass zp p];norm_num)
def tested (φ:E4→ℝ)(z:ℝ)(p:E4):ℝ:=∫x,P z p x*φ x
theorem section_int{z:ℝ}(zp:0<z)(p:E4){φ:E4→ℝ}(hc:Continuous φ){M:ℝ}(bd:∀x,‖φ x‖≤M):
    Integrable (fun x=>P z p x*φ x) ∧ (∫x,‖P z p x*φ x‖)≤M:=by
  have C:Continuous (fun x=>P z p x*φ x):=((P_joint zp).comp (continuous_const.prodMk continuous_id)).mul hc
  have J:Integrable (fun x=>M*P z p x):=(P_int zp p).const_mul M
  have B(x:E4):‖P z p x*φ x‖≤M*P z p x:=by
    rw [norm_mul,Real.norm_of_nonneg (P_nonneg zp p x),mul_comm M]
    exact mul_le_mul_of_nonneg_left (bd x) (P_nonneg zp p x)
  have I:Integrable (fun x=>P z p x*φ x):=J.mono' C.aestronglyMeasurable (.of_forall B)
  refine ⟨I,?_⟩
  have h:=integral_mono_ae I.norm J (.of_forall B)
  rwa [integral_const_mul,P_mass zp p,mul_one] at h
theorem fubini_test (μ:Measure E4)[IsFiniteMeasure μ]{z:ℝ}(zp:0<z){φ:E4→ℝ}(hc:Continuous φ){M:ℝ}(bd:∀x,‖φ x‖≤M):
    (∫x,(∫p,P z x p ∂μ)*φ x)=∫p,tested φ z p ∂μ:=by
  have C:Continuous (fun a:E4×E4=>P z a.1 a.2*φ a.2):=(P_joint zp).mul (hc.comp continuous_snd)
  have I:Integrable (fun a:E4×E4=>P z a.1 a.2*φ a.2) (μ.prod volume):=by
    apply (integrable_prod_iff C.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun p=>(section_int zp p hc bd).1,?_⟩
    apply (integrable_const M).mono' C.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
    exact (section_int zp p hc bd).2
  have H:=integral_integral_swap (f:=fun p x=>P z p x*φ x) I
  rw [show (fun x:E4=>(∫p,P z x p ∂μ)*φ x)=(fun x=>∫p,P z p x*φ x ∂μ) by
    funext x;rw [integral_mul_const];congr 1;apply integral_congr_ae;exact .of_forall fun p=>(P_symm z p x).symm]
  exact H.symm
theorem weak_peak (μ:Measure E4)[IsFiniteMeasure μ]{φ:E4→ℝ}(hc:Continuous φ){M:ℝ}(bd:∀x,‖φ x‖≤M):
    Tendsto (fun z:ℝ=>∫p,tested φ z p ∂μ) (𝓝[>]0) (𝓝 (∫p,φ p ∂μ)):=by
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>M)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have C:Continuous (fun a:E4×E4=>P z a.1 a.2*φ a.2):=(P_joint hz).mul (hc.comp continuous_snd)
    exact C.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact .of_forall fun p=>(norm_integral_le_integral_norm (fun x=>P z p x*φ x)).trans (section_int hz p hc bd).2
  · exact integrable_const M
  · apply Filter.Eventually.of_forall
    intro p
    have hp:Integrable (unitShape 3):=Integrable.of_integral_ne_zero (by rw [unitShape_integral (d:=3) (by norm_num)];norm_num)
    have H:=AdS5CFT4.Protected.RS5.Source.true_source_limit hp p hc bd
    rw [unitShape_integral (d:=3) (by norm_num),one_mul] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold tested P
    simp_rw [boundaryPeak_dilation 3 hz]
theorem weak_physical_tube (μ:Measure E4)[IsFiniteMeasure μ](h Q:ℝ)(qn:Q≠0){φ:E4→ℝ}(hc:Continuous φ){M:ℝ}(bd:∀x,‖φ x‖≤M):
    Tendsto (fun z:ℝ=>∫x,tubeDensity μ h Q x z*φ x) (𝓝[>]0) (𝓝 (∫p,φ p ∂μ)):=by
  apply (weak_peak μ hc bd).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp_rw [physical_tube μ h Q qn _ hz]
  exact (fubini_test μ hz hc bd).symm
#print axioms fubini_test
#print axioms weak_physical_tube
end AdS5CFT4.Moduli.D3TubeFlux
