import AdS5CFT4.Moduli.LLMAdjacentCoherentTV
import AdS5CFT4.Moduli.LLMAxisMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real Set Filter MeasureTheory Finset
open scoped Interval Topology BigOperators ENNReal

def axisStepKernel(c s:ℝ):ℝ:=2*c^2/(s+c^2)^3
lemma axis_kernel_deriv{c s:ℝ}(cp:0<c)(sp:0<s):HasDerivAt (microscopicKernel c) (-axisStepKernel c s) s:=by
 have Z:s+c^2≠0:=by positivity
 have H:=(hasDerivAt_const s (c^2)).div (((hasDerivAt_id s).add_const (c^2)).pow 2) (pow_ne_zero 2 Z)
 apply H.congr_deriv
 unfold axisStepKernel
 simp only [Pi.pow_apply,id_eq]
 field_simp [Z] <;>ring
lemma axis_kernel_integrable(k:ℕ){c:ℝ}(cp:0<c):IntegrableOn (fun s=>microscopicKernel c s*gammaWeight k s) (Ioi 0):=by
 apply (gamma_axis_int k cp).congr
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
 rw [axis_radial_eq c hs.le]
lemma step_kernel_integrable(k:ℕ){c:ℝ}(cp:0<c):IntegrableOn (fun s=>axisStepKernel c s*gammaWeight k s) (Ioi 0):=by
 have M:Measurable (fun s=>axisStepKernel c s*gammaWeight k s):=by unfold axisStepKernel gammaWeight;fun_prop
 apply ((gamma_weight_integrable k).const_mul (2/c^4)).mono' M.aestronglyMeasurable
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
 have sp:0<s:=hs
 have P:0≤gammaWeight k s:=(gammaWeight_pos k sp).le
 rw [Real.norm_eq_abs,abs_of_nonneg (by unfold axisStepKernel;positivity)]
 apply mul_le_mul_of_nonneg_right _ P
 unfold axisStepKernel
 calc
  _≤2*c^2/(c^2)^3:=div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (sq_nonneg c) (by linarith) _)
  _=_:=by field_simp [cp.ne'] <;>ring
lemma gamma_tail(k:ℕ):Tendsto (gammaWeight k) atTop (𝓝 0):=by
 have H:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) 1 (by norm_num)).div_const (k.factorial:ℝ)
 change Tendsto (fun s:ℝ=>s^k*Real.exp (-s)/(k.factorial:ℝ)) atTop (𝓝 0)
 simpa [Real.rpow_natCast,neg_one_mul] using H
lemma kernel_tail(c:ℝ):Tendsto (microscopicKernel c) atTop (𝓝 0):=by
 have H:=(tendsto_pow_atTop (by decide:(2:ℕ)≠0)).comp (tendsto_atTop_add_const_right _ (c^2) tendsto_id)
 have J:=(tendsto_inv_atTop_zero.comp H).const_mul (c^2)
 change Tendsto (fun s:ℝ=>c^2/(s+c^2)^2) atTop (𝓝 0)
 simpa [div_eq_mul_inv] using J
theorem actual_adjacent_axis_step(k:ℕ){c:ℝ}(cp:0<c):
 gammaMoment k (axisRadial c)-gammaMoment (k+1) (axisRadial c)=∫s in Ioi (0:ℝ),axisStepKernel c s*gammaWeight (k+1) s:=by
 let P(s:ℝ):ℝ:=microscopicKernel c s*gammaWeight (k+1) s
 have C:ContinuousAt (microscopicKernel c) 0:=by
  unfold microscopicKernel
  exact continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2) (show (0+c^2)^2≠0 by positivity)
 have G:Continuous (gammaWeight (k+1)):=by unfold gammaWeight;fun_prop
 have CP:ContinuousWithinAt P (Ici 0) 0:=(C.mul G.continuousAt).continuousWithinAt
 have D(s:ℝ)(hs:s∈Set.Ioi (0:ℝ)):HasDerivAt P (microscopicKernel c s*gammaWeight k s-microscopicKernel c s*gammaWeight (k+1) s-axisStepKernel c s*gammaWeight (k+1) s) s:=by
  apply ((axis_kernel_deriv cp hs).mul (gamma_succ_jet k s)).congr_deriv
  ring
 have X:=axis_kernel_integrable k cp
 have Y:=axis_kernel_integrable (k+1) cp
 have Z:=step_kernel_integrable (k+1) cp
 have T:Tendsto P atTop (𝓝 0):=by simpa [P] using (kernel_tail c).mul (gamma_tail (k+1))
 have E:=integral_Ioi_of_hasDerivAt_of_tendsto CP D ((X.sub Y).sub Z) T
 have P0:P 0=0:=by simp [P,gammaWeight]
 rw [P0,sub_zero] at E
 change (∫s in Set.Ioi (0:ℝ), (((fun s=>microscopicKernel c s*gammaWeight k s)-(fun s=>microscopicKernel c s*gammaWeight (k+1) s))-(fun s=>axisStepKernel c s*gammaWeight (k+1) s)) s)=0 at E
 rw [integral_sub' (X.sub Y) Z,integral_sub' X Y] at E
 have A(n:ℕ):(∫s in Ioi (0:ℝ),microscopicKernel c s*gammaWeight n s)=gammaMoment n (axisRadial c):=by
  unfold gammaMoment;apply setIntegral_congr_fun measurableSet_Ioi;intro s hs;dsimp only;rw [axis_radial_eq c hs.le]
 rw [A,A] at E
 linarith
theorem actual_axis_step_positive(k:ℕ){c:ℝ}(cp:0<c):0<gammaMoment k (axisRadial c)-gammaMoment (k+1) (axisRadial c):=by
 rw [actual_adjacent_axis_step k cp]
 let F(s:ℝ):ℝ:=axisStepKernel c s*gammaWeight (k+1) s
 have I:IntegrableOn F (Ioi (0:ℝ)):=step_kernel_integrable (k+1) cp
 have P(s:ℝ)(hs:0<s):0<F s:=by unfold F axisStepKernel;positivity [gammaWeight_pos (k+1) hs]
 have H:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] F:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (P s hs).le
 apply (integral_pos_iff_support_of_nonneg_ae H I).mpr
 have S:Ioc (1:ℝ) 2⊆Function.support F:=by intro s hs;exact (P s (by linarith [hs.1])).ne'
 have E:(volume.restrict (Ioi (0:ℝ))) (Ioc (1:ℝ) 2)=1:=by
  rw [Measure.restrict_apply measurableSet_Ioc,Set.inter_eq_left.mpr (by intro s hs;exact show 0<s by linarith [hs.1]),Real.volume_Ioc]
  norm_num
 have A:=measure_mono (μ:=volume.restrict (Ioi (0:ℝ))) S
 rw [E] at A
 exact (show (0:ℝ≥0∞)<1 by norm_num).trans_le A

def setAxisMean(S:Finset ℕ)(c:ℝ):ℝ:=1/2-∑k∈S,gammaMoment k (axisRadial c)
theorem actual_set_axis_mean {n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u){c:ℝ}(cp:0<c):
 (expect u (axisEmpirical (n+2) (c/sqrt ((n+2:ℕ):ℝ)))).re=setAxisMean (univ.image u) c:=by
 rw [actual_axis_mean hu cp]
 unfold setAxisMean
 rw [sum_image (fun a _ b _ e=>hu e)]
theorem actual_adjacent_axis_rise(S:Finset ℕ){k:ℕ}(hk:k∈S)(hn:k+1∉S){c:ℝ}(cp:0<c):
 setAxisMean S c<setAxisMean (moveLevel S k) c:=by
 unfold setAxisMean moveLevel
 rw [sum_insert (fun e=>hn (mem_erase.mp e).2)]
 have E:=sum_erase_add S (fun j=>gammaMoment j (axisRadial c)) hk
 linarith [E,actual_axis_step_positive k cp]
#print axioms actual_adjacent_axis_step
#print axioms actual_axis_step_positive
#print axioms actual_set_axis_mean
#print axioms actual_adjacent_axis_rise
end AdS5CFT4.Moduli.LLM.Probe
