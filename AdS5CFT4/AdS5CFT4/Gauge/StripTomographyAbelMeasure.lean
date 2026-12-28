import AdS5CFT4.Gauge.StripTomographyBeta
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! Genuine Tonelli computation of the nonnegative Abel transform.
The triangular support is part of the measurable kernel. The
two square-root factors compose to π on the interior, and zero
outside. No interchange of conditionally convergent real
integrals or divergent endpoint evaluation is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripTomography
open Real MeasureTheory Set Filter
open scoped ENNReal
def kernel(s t:ℝ):ℝ≥0∞:=
  if t∈Ioo 0 s then ENNReal.ofReal (1/sqrt (s-t)) else 0
def transform(g:ℝ→ℝ≥0∞)(s:ℝ):ℝ≥0∞:=∫⁻ t,kernel s t*g t

theorem joint_measurable:Measurable (fun p:ℝ×ℝ=>kernel p.1 p.2):=by
  unfold kernel
  apply Measurable.ite
  · have H:{p:ℝ×ℝ|p.2∈Ioo 0 p.1}=
      {p:ℝ×ℝ|0<p.2}∩{p:ℝ×ℝ|p.2<p.1}:=rfl
    rw [H]
    exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  · fun_prop
  · exact measurable_const

theorem kernel_left(s:ℝ):Measurable (kernel s):=
  joint_measurable.comp (measurable_const.prodMk measurable_id)
theorem kernel_right(t:ℝ):Measurable (fun s=>kernel s t):=
  joint_measurable.comp (measurable_id.prodMk measurable_const)

theorem actual_composed_kernel(s t:ℝ):
    (∫⁻r,kernel s r*kernel r t)=(if t∈Ioo 0 s then ENNReal.ofReal π else 0):=by
  split_ifs with ht
  · have E:(∫⁻r,kernel s r*kernel r t)=∫⁻r in Ioo t s,ENNReal.ofReal (pairKernel t s r):=by
      rw [←lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro r
      by_cases h:r∈Ioo t s
      · have A:r∈Ioo 0 s:=⟨ht.1.trans h.1,h.2⟩
        have B:t∈Ioo 0 r:=⟨ht.1,h.1⟩
        rw [Set.indicator_of_mem h,kernel,if_pos A,kernel,if_pos B]
        unfold pairKernel
        rw [ENNReal.ofReal_mul (by positivity)]
      · rw [Set.indicator_of_notMem h]
        unfold kernel
        by_cases A:r∈Ioo 0 s
        · rw [if_pos A]
          have N:t∉Ioo 0 r:=by intro B;exact h ⟨B.2,A.2⟩
          rw [if_neg N,mul_zero]
        · rw [if_neg A,zero_mul]
    rw [E,←ofReal_integral_eq_lintegral_ofReal (actual_pair_integrable ht.2)
      (ae_of_all _ fun r=>by unfold pairKernel;positivity),actual_pair_integral ht.2]
  · have Z:∀r,kernel s r*kernel r t=0:=by
      intro r;unfold kernel
      by_cases A:r∈Ioo 0 s
      · rw [if_pos A]
        have N:t∉Ioo 0 r:=by intro B;exact ht ⟨B.1,B.2.trans A.2⟩
        rw [if_neg N,mul_zero]
      · rw [if_neg A,zero_mul]
    simp_rw [Z]
    simp

theorem genuine_double_abel(G:ℝ→ℝ≥0∞)(Hg:Measurable G)(s:ℝ):
    transform (transform G) s=ENNReal.ofReal π*(∫⁻t in Ioo 0 s,G t):=by
  have M:AEMeasurable (Function.uncurry (fun r t=>kernel s r*kernel r t*G t))
      ((volume:Measure ℝ).prod volume):=by
    apply Measurable.aemeasurable
    exact (((kernel_left s).comp measurable_fst).mul joint_measurable).mul (Hg.comp measurable_snd)
  calc
    transform (transform G) s = ∫⁻r,∫⁻t,kernel s r*kernel r t*G t:=by
      unfold transform
      apply lintegral_congr
      intro r
      have H:Measurable (fun t=>kernel r t*G t):=(kernel_left r).mul Hg
      rw [←lintegral_const_mul _ H]
      apply lintegral_congr
      intro t;rw [mul_assoc]
    _=∫⁻t,∫⁻r,kernel s r*kernel r t*G t:=lintegral_lintegral_swap M
    _=∫⁻t,(if t∈Ioo 0 s then ENNReal.ofReal π else 0)*G t:=by
      apply lintegral_congr
      intro t
      have H:Measurable (fun r=>kernel s r*kernel r t):=(kernel_left s).mul (kernel_right t)
      rw [lintegral_mul_const _ H,actual_composed_kernel]
    _=ENNReal.ofReal π*(∫⁻t in Ioo 0 s,G t):=by
      rw [←lintegral_const_mul _ Hg,←lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro t
      by_cases H:t∈Ioo 0 s
      · simp [H]
      · simp [H]

#print axioms actual_composed_kernel
#print axioms genuine_double_abel
end AdS5CFT4.Gauge.StripTomography
