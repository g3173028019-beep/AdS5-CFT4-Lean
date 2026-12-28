import AdS5CFT4.Moduli.RGDiskStripTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-! True finite one-turning connected strip widths. The cap kernel is
integrable even at the turning singularity, with an actual arccos
primitive. The infinite-depth limit is taken using dominated convergence
on the same measured half-line, never by substituting infinity into a
turning profile. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB.Strip
open Real Set Filter MeasureTheory
open scoped Topology Interval
def primitive(L a t:ℝ):ℝ:=arccos (E L a t)/(2*k L a)
theorem primitive_cont(L a:ℝ):Continuous (primitive L a):=by unfold primitive E;fun_prop
theorem primitive_zero(L a:ℝ):primitive L a 0=0:=by simp [primitive,E]
theorem primitive_limit {L a:ℝ}(lp:0<L)(ap:0<a):
    Tendsto (primitive L a) atTop (𝓝 (π/(4*k L a))) :=by
  have q:=(continuous_arccos.continuousAt (x:=0)).tendsto.comp (E_tends lp ap)
  have d:=q.div_const (2*k L a)
  have eq:arccos (0:ℝ)/(2*k L a)=π/(4*k L a):=by rw [arccos_zero];ring
  change Tendsto (primitive L a) atTop (𝓝 (arccos 0/(2*k L a))) at d
  rw [eq] at d
  exact d
theorem cap_positive {L a t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t):0<capKernel L a t:=by
  have e:1<exp (4*k L a*t):=one_lt_exp_iff.mpr (by positivity [kpos lp ap])
  unfold capKernel;positivity [sub_pos.mpr e]
theorem primitive_jet {L a t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t):
    HasDerivAt (primitive L a) (capKernel L a t) t:=by
  have kp:=kpos lp ap
  have p:0<E L a t:=exp_pos _
  have e:E L a t<1:=by unfold E;rw [←exp_zero,exp_lt_exp];nlinarith [mul_pos kp tp]
  have d:HasDerivAt (E L a) (-2*k L a*E L a t) t:=by
    apply ((((hasDerivAt_id t).const_mul (-2*k L a)).exp)).congr_deriv
    unfold E;simp only [id_eq];ring
  apply (((hasDerivAt_arccos (show E L a t≠ -1 by linarith) e.ne).comp t d).div_const (2*k L a)).congr_deriv
  have gap:0<1-E L a t^2:=by nlinarith
  have er:exp (4*k L a*t)=1/E L a t^2:=by
    unfold E;rw [one_div,←exp_nat_mul,←exp_neg];congr 1;ring
  have s:sqrt (exp (4*k L a*t)-1)=sqrt (1-E L a t^2)/E L a t:=by
    have pos:0<exp (4*k L a*t)-1:=sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
    apply (sqrt_eq_iff_eq_sq pos.le (by positivity)).mpr
    rw [er,div_pow,sq_sqrt gap.le]
    field_simp [p.ne']
  rw [capKernel,s]
  field_simp [kp.ne',(sqrt_pos.mpr gap).ne',p.ne'] <;>ring
theorem cap_integrable {L a:ℝ}(lp:0<L)(ap:0<a):IntegrableOn (capKernel L a) (Ioi 0):=
  integrableOn_Ioi_deriv_of_nonneg (primitive_cont L a).continuousWithinAt
    (fun t ht=>primitive_jet lp ap ht) (fun t ht=>(cap_positive lp ap ht).le) (primitive_limit lp ap)
theorem cap_integral {L a:ℝ}(lp:0<L)(ap:0<a):
    (∫t in Ioi (0:ℝ),capKernel L a t)=π/(4*k L a):=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (a:=0) (primitive_cont L a).continuousWithinAt
    (fun t ht=>primitive_jet lp ap ht) (fun t ht=>(cap_positive lp ap ht).le) (primitive_limit lp ap),
    primitive_zero,sub_zero]
def truncated(L a s:ℝ):ℝ→ℝ:=(Ioo 0 s).indicator (kernel L a s)
def halfWidth(L a s:ℝ):ℝ:=∫t in Ioi (0:ℝ),truncated L a s t
theorem truncated_meas(L a s:ℝ):Measurable (truncated L a s):=by
  unfold truncated
  apply Measurable.indicator _ measurableSet_Ioo
  unfold kernel ratioExponent AC
  fun_prop
theorem truncated_bound {L a s t:ℝ}(lp:0<L)(ap:0<a)(tp:0<t):
    0≤truncated L a s t ∧ truncated L a s t<capKernel L a t:=by
  unfold truncated
  by_cases h:t∈Ioo 0 s
  · rw [indicator_of_mem h]
    have k:=kernel_bound lp ap h.1 h.2
    exact ⟨k.1.le,k.2⟩
  · rw [indicator_of_notMem h]
    exact ⟨le_rfl,cap_positive lp ap tp⟩
theorem truncated_integrable {L a:ℝ}(lp:0<L)(ap:0<a)(s:ℝ):
    IntegrableOn (truncated L a s) (Ioi 0):=by
  apply (cap_integrable lp ap).mono' (truncated_meas L a s).aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ (fun t ht=>by
    have b:=truncated_bound lp ap (s:=s) ht
    rw [Real.norm_of_nonneg b.1];exact b.2.le)
theorem sharp_width_limit {L a:ℝ}(lp:0<L)(ap:0<a):
    Tendsto (halfWidth L a) atTop (𝓝 (π/(4*k L a))) :=by
  rw [←cap_integral lp ap]
  apply tendsto_integral_filter_of_dominated_convergence (capKernel L a)
  · exact Eventually.of_forall (fun s=>(truncated_meas L a s).aestronglyMeasurable)
  · filter_upwards [] with s
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ (fun t ht=>by
      have b:=truncated_bound lp ap (s:=s) ht
      rw [Real.norm_of_nonneg b.1];exact b.2.le)
  · exact cap_integrable lp ap
  · rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro t tp
    apply (kernel_tail lp ap tp).congr'
    filter_upwards [eventually_gt_atTop t] with s h
    exact (indicator_of_mem (show t∈Ioo 0 s from ⟨tp,h⟩) _).symm
theorem strict_bound {L a s:ℝ}(lp:0<L)(ap:0<a):
    halfWidth L a s<π/(4*k L a):=by
  rw [←cap_integral lp ap,halfWidth,←sub_pos,←integral_sub (cap_integrable lp ap) (truncated_integrable lp ap s)]
  apply (integral_pos_iff_support_of_nonneg_ae _ ((cap_integrable lp ap).sub (truncated_integrable lp ap s))).mpr
  · have sub:Ioo (1:ℝ) 2⊆Function.support (fun t=>capKernel L a t-truncated L a s t):=by
      intro t ht
      exact (sub_pos.mpr (truncated_bound lp ap (s:=s) (one_pos.trans ht.1)).2).ne'
    have H:0<volume.restrict (Ioi (0:ℝ)) (Ioo (1:ℝ) 2):=by
      have eq:Ioo (1:ℝ) 2 ∩ Ioi 0=Ioo 1 2:=inter_eq_left.mpr (fun t ht=>one_pos.trans ht.1)
      rw [Measure.restrict_apply measurableSet_Ioo,eq,Real.volume_Ioo]
      norm_num
    exact H.trans_le (measure_mono sub)
  · change ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),0≤capKernel L a t-truncated L a s t
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ (fun t ht=>sub_nonneg.mpr (truncated_bound lp ap (s:=s) ht).2.le)
theorem width_agrees {L a s:ℝ}(lp:0<L)(ap:0<a):
    halfWidth L a s=∫t in Ioo 0 s,kernel L a s t:=by
  unfold halfWidth truncated
  have e:Ioo (0:ℝ) s ∩ Ioi 0=Ioo 0 s:=inter_eq_left.mpr (fun _ h=>h.1)
  rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,e]
#print axioms primitive_jet
#print axioms cap_integral
#print axioms sharp_width_limit
#print axioms strict_bound
#print axioms width_agrees
end AdS5CFT4.Moduli.RGWall.Disk.CB.Strip
