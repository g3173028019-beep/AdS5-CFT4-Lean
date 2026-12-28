import AdS5CFT4.Gauge.ROpticalImageIntegral

/-! # Vanishing thermal R-current optical sum, with the vacuum subtracted
Positive-frequency excess is absolutely integrable: each complex thermal
image contributes an absolute integral 1/(n+1)², but its real integral
vanishes. This licenses the sum/integral exchange across the IR endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Filter Set MeasureTheory
open scoped Topology
private def major (t:ℝ):=∑'n,‖image n t‖
private def imageReal (n:ℕ) (t:ℝ):=2*(image n t).re
private theorem major_at {t:ℝ} (pt:0<t):Summable (fun n=>‖image n t‖):=by
  have lt:‖ray t‖<1:=by rw [(ray_data t).1];exact Real.exp_lt_one_iff.mpr (by linarith)
  have s:=(summable_geometric_of_lt_one (norm_nonneg (ray t)) lt).mul_left (‖(t:ℂ)‖*‖ray t‖)
  apply s.congr;intro n;simp [image,norm_mul,norm_pow,pow_succ];ring
private theorem major_int:IntegrableOn major (Ioi 0):=by
  have h:=integral_tsum_of_summable_integral_norm (μ:=volume.restrict (Ioi 0))
    (F:=fun n t=>‖image n t‖) (fun n=>(image_integrable n).norm)
    (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using sum_abs_integrals)
  apply Integrable.of_integral_ne_zero
  change (∫ t in Ioi 0,∑'n,‖image n t‖)≠0
  rw [←h]
  apply ne_of_gt
  refine sum_abs_integrals.tsum_pos (fun _=>integral_nonneg (fun _=>norm_nonneg _)) 0 ?_
  rw [abs_integral];unfold freq;norm_num
private theorem term_norm (n:ℕ) (t:ℝ):‖imageReal n t‖≤2*‖image n t‖:=by
  unfold imageReal;rw [norm_mul,show ‖(2:ℝ)‖=2 by norm_num,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
private theorem term_int (n:ℕ):IntegrableOn (imageReal n) (Ioi 0):=
  (image_integrable n).re.const_mul 2
private theorem sum_term_int:Summable (fun n=>∫t:ℝ in Ioi 0,‖imageReal n t‖):=by
  apply Summable.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ (sum_abs_integrals.mul_left 2)
  intro n;rw [←integral_const_mul]
  exact integral_mono ((term_int n).norm) ((image_integrable n).norm.const_mul 2) (term_norm n)

theorem excess_integrable:IntegrableOn excess (Ioi 0):=by
  apply (major_int.const_mul 2).mono'
  · have h:Measurable excess:=by unfold excess ratio;fun_prop
    exact h.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have s:=major_at ht
    have rs:=s.mul_left 2
    have tbound:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>term_norm n t) rs
    change ‖excess t‖≤2*major t
    rw [←(expansion ht).tsum_eq]
    calc
      _ ≤ ∑'n,‖imageReal n t‖ := norm_tsum_le_tsum_norm tbound
      _ ≤ ∑'n,2*‖image n t‖:= tbound.tsum_le_tsum (fun n=>term_norm n t) rs
      _ = _ := tsum_mul_left

private theorem real_image_integral (n:ℕ):(∫t:ℝ in Ioi 0,imageReal n t)=0:=by
  unfold imageReal;rw [integral_const_mul]
  have r:=integral_re (image_integrable n)
  change (∫t:ℝ in Ioi 0,(image n t).re)=(∫t:ℝ in Ioi 0,image n t).re at r
  rw [r,exact_image_integral];simp [Complex.div_re, pow_two,Complex.mul_im]

theorem excess_integral:(∫t:ℝ in Ioi 0,excess t)=0:=by
  have h:=integral_tsum_of_summable_integral_norm (μ:=volume.restrict (Ioi 0)) term_int sum_term_int
  rw [setIntegral_congr_fun measurableSet_Ioi (g:=fun t=>∑'n,imageReal n t) (fun t ht=>(expansion ht).tsum_eq.symm),←h]
  simp_rw [real_image_integral];simp

#print axioms excess_integrable
#print axioms excess_integral
end AdS5CFT4.Gauge.ROptics.Source
