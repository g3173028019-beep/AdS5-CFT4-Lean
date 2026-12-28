import AdS5CFT4.Protected.PBHMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual leading radial coefficient of the PBH vector:
∫₀ᶻ rF(r)dr/z²→F(0)/2. Genuine scaling Jacobian of interval
measure and dominated convergence on fixed unit interval.
No assumed Taylor expansion of inverse metric. -/
noncomputable section
namespace AdS5CFT4.Protected.PBH
open Real MeasureTheory Set Filter
open scoped Topology
abbrev unitMeasure:Measure ℝ:=volume.restrict (Ioc 0 1)
lemma weighted_scale(F:ℝ→ℝ)(z:ℝ)(hz:0<z):
    (∫r in (0:ℝ)..z,r*F r)/z^2=∫t in (0:ℝ)..1,t*F (z*t):=by
  have H:=intervalIntegral.integral_comp_mul_left (f:=fun r:ℝ=>r*F r) (a:=0) (b:=1) (c:=z) hz.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at H
  have G:(∫t in (0:ℝ)..1,z*t*F (z*t))=z*(∫t in (0:ℝ)..1,t*F (z*t)):=by
    simp_rw [mul_assoc];rw [intervalIntegral.integral_const_mul]
  rw [G] at H
  field_simp [hz.ne'] at H ⊢;linarith

theorem actual_weighted_limit(F:ℝ→ℝ)(hF:Continuous F):
    Tendsto (fun z:ℝ=>(∫r in (0:ℝ)..z,r*F r)/z^2) (𝓝[>] (0:ℝ)) (𝓝 (F 0/2)):=by
  obtain ⟨C,B⟩:=(isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn hF.continuousOn
  have hC:0≤C:=le_trans (norm_nonneg _) (B 0 (by norm_num))
  have H:Tendsto (fun z:ℝ=>∫t,t*F (z*t) ∂unitMeasure) (𝓝[>] 0) (𝓝 (∫t,t*F 0 ∂unitMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun _:ℝ=>C)
    · exact Eventually.of_forall fun z=>((continuous_id.mul (hF.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    · have N:∀ᶠ z in 𝓝[>] (0:ℝ),z∈Ioo 0 1:=Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [N] with z hz
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
      have P:z*t∈Icc (-1:ℝ) 1:=⟨by nlinarith [mul_nonneg hz.1.le ht.1.le],(mul_le_mul_of_nonneg_right hz.2.le ht.1.le).trans (by simpa using ht.2)⟩
      rw [norm_mul,Real.norm_eq_abs t,abs_of_nonneg ht.1.le]
      exact (mul_le_mul_of_nonneg_left (B _ P) ht.1.le).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hC])
    · exact integrable_const _
    · exact ae_of_all _ fun t=>by
        have H:Continuous (fun z:ℝ=>t*F (z*t)):=continuous_const.mul (hF.comp (continuous_id.mul continuous_const))
        have J:ContinuousWithinAt (fun z:ℝ=>t*F (z*t)) (Ioi 0) 0:=H.continuousAt.continuousWithinAt
        simpa using J.tendsto
  have J:(∫t,t*F 0 ∂unitMeasure)=F 0/2:=by
    change (∫t in Ioc (0:ℝ) 1,t*F 0)=_
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_mul_const,integral_id]
    ring
  rw [J] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  rw [weighted_scale F z hz,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
theorem XiT_leading(D:LocalFG)(x:X)(i:B):Tendsto (fun z:ℝ=>XiT D z x i/z^2) (𝓝[>] 0) (𝓝 (grad D 0 x i/2)):=
  actual_weighted_limit (fun r=>grad D r x i) (grad_cont D x i)
#print axioms actual_weighted_limit
#print axioms XiT_leading
end AdS5CFT4.Protected.PBH
