import AdS5CFT4.Perturbative.BESPlateauBessel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! Actual finite Hilbert trial, supported at thermal t∈(0,1].
The inverse Bose weight is uniformly bounded on the support. The
scale t↦g t exposes the true 1/g³ norm-squared bound. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped Interval ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
theorem thermal_lower {t:ℝ}(T:t∈Ioc (0:ℝ) 1):1/exp 1≤z t:=by
  have U:=convexOn_exp.2 (x:=0) (y:=1) (mem_univ _) (mem_univ _)
    (show 0≤1-t by linarith [T.2]) T.1.le (show 1-t+t=1 by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,exp_zero] at U
  unfold z boseMoment
  rw [pow_one]
  have E:0 < exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T.1)
  rw [div_le_div_iff₀ (exp_pos 1) E]
  linarith [T.1]
def plateauRaw(g t:ℝ):ℝ:=(Ioc (0:ℝ) 1).indicator (fun t=>plateau (g*t)/(4*g*z t)) t

theorem plateauRaw_meas(g:ℝ):Measurable (plateauRaw g):=by
  unfold plateauRaw
  exact ((plateau_meas.comp (measurable_const.mul measurable_id)).div
    (measurable_const.mul z_meas)).indicator measurableSet_Ioc

theorem plateauRaw_bound {g:ℝ}(G:0 < g)(t:ℝ):
    |plateauRaw g t|≤10*exp 1/(4*g*π):=by
  unfold plateauRaw
  by_cases T:t∈Ioc (0:ℝ) 1
  · rw [indicator_of_mem T]
    have Z:0 < z t:=lt_of_lt_of_le (one_div_pos.mpr (exp_pos 1)) (thermal_lower T)
    rw [abs_div,abs_of_pos (show 0 < 4*g*z t by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    have A:=thermal_lower T
    have B:1≤exp 1*z t:=by
      have E:1≤z t*exp 1:=(div_le_iff₀ (exp_pos 1)).mp A
      linarith only [E]
    have E:10/π≤10*exp 1/(4*g*π)*(4*g*z t):=by
      rw [show 10*exp 1/(4*g*π)*(4*g*z t)=(10/π)*(exp 1*z t) by field_simp <;> ring]
      exact (le_mul_of_one_le_right (by positivity) B)
    exact (plateau_bound _).trans E
  · rw [indicator_of_notMem T,abs_zero];positivity

theorem plateauRaw_memLp {g:ℝ}(G:0 < g):MemLp (plateauRaw g) 2 thermalMeasure:=by
  apply (memLp_two_iff_integrable_sq (plateauRaw_meas g).aestronglyMeasurable).mpr
  apply (integrable_const (μ:=thermalMeasure) ((10*exp 1/(4*g*π))^2)).mono'
    ((plateauRaw_meas g).pow_const _).aestronglyMeasurable
  exact ae_of_all _ fun t=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (plateauRaw_bound G t) 2

def plateauH {g:ℝ}(G:0 < g):H:=(plateauRaw_memLp G).toLp _
theorem plateauH_ae {g:ℝ}(G:0 < g):plateauH G=ᵐ[thermalMeasure] plateauRaw g:=
  MemLp.coeFn_toLp (plateauRaw_memLp G)

theorem plateauH_norm_real {g:ℝ}(G:0 < g):
    ‖plateauH G‖^2=∫t in Ioi (0:ℝ),z t*plateauRaw g t^2:=by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  have E:(∫t,⟪(plateauH G) t,(plateauH G) t⟫_ℝ ∂thermalMeasure)=
    ∫t,plateauRaw g t^2 ∂thermalMeasure:=by
    apply integral_congr_ae
    filter_upwards [plateauH_ae G] with t T
    rw [T,Real.inner_apply,pow_two]
  rw [E,thermal_measure_integral]

theorem plateauH_norm_bound {g:ℝ}(G:0 < g):
    ‖plateauH G‖^2≤exp 1/(16*g^3)*(∫x,plateau x^2 ∂positiveVolume):=by
  have P:IntegrableOn (fun t:ℝ=>exp 1/(16*g^2)*plateau (g*t)^2) (Ioi 0):=by
    have I:IntegrableOn (fun t:ℝ=>plateau (g*t)^2) (Ioi 0):=by
      apply (integrableOn_Ioi_comp_mul_left_iff (fun u:ℝ=>plateau u^2) 0 G).2
      rw [mul_zero]
      exact plateau_sq_L1
    exact I.const_mul _
  have W:∀t,0<t→z t*plateauRaw g t^2≤exp 1/(16*g^2)*plateau (g*t)^2:=by
    intro t T
    unfold plateauRaw
    by_cases E:t∈Ioc (0:ℝ) 1
    · rw [indicator_of_mem E]
      have Z:0 < z t:=lt_of_lt_of_le (one_div_pos.mpr (exp_pos 1)) (thermal_lower E)
      have I:(z t)⁻¹≤exp 1:=by
        have E0:=thermal_lower E
        have E1:=one_div_le_one_div_of_le (one_div_pos.mpr (exp_pos 1)) E0
        simpa [one_div] using E1
      have F:z t*(plateau (g*t)/(4*g*z t))^2=(z t)⁻¹*(plateau (g*t)^2/(16*g^2)):=by field_simp [Z.ne'] <;> ring
      rw [F]
      calc _≤exp 1*(plateau (g*t)^2/(16*g^2)):=mul_le_mul_of_nonneg_right I (by positivity)
           _=_:=by ring
    · rw [indicator_of_notMem E,zero_pow (by norm_num),mul_zero]
      positivity
  have I:IntegrableOn (fun t:ℝ=>z t*plateauRaw g t^2) (Ioi 0):=by
    apply P.mono' (z_meas.mul ((plateauRaw_meas g).pow_const _)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    change ‖z t*plateauRaw g t^2‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (z_pos T) (sq_nonneg _))]
    exact W t T
  rw [plateauH_norm_real G]
  calc
    _≤∫t in Ioi (0:ℝ),exp 1/(16*g^2)*plateau (g*t)^2:=by
      apply integral_mono_ae I P
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      exact W t T
    _=_:=by
      rw [integral_const_mul,integral_comp_mul_left_Ioi (fun u:ℝ=>plateau u^2) 0 G,mul_zero,smul_eq_mul]
      ring

theorem plateauH_moment {g:ℝ}(G:0 < g)(r:ℝ):
    4*g^2*evenMoment g (plateauH G) r=∫x in (0:ℝ)..g,plateau x*bessel0 (r*x):=by
  unfold evenMoment featureMoment
  have E:(∫t,evenFeature g r t*plateauH G t ∂thermalMeasure)=
      ∫t,evenFeature g r t*plateauRaw g t ∂thermalMeasure:=by
    apply integral_congr_ae
    filter_upwards [plateauH_ae G] with t T
    rw [T]
  rw [E,thermal_measure_integral]
  have F:(∫t in Ioi (0:ℝ),z t*(evenFeature g r t*plateauRaw g t))=
      ∫t in Ioc (0:ℝ) 1,(1/(4*g))*(plateau (g*t)*bessel0 (g*r*t)):=by
    have V:(volume.restrict (Ioi (0:ℝ))).restrict (Ioc 0 1)=volume.restrict (Ioc 0 1):=by
      rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self]
    rw [←V,←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    unfold plateauRaw evenFeature
    by_cases Q:t∈Ioc (0:ℝ) 1
    · rw [indicator_of_mem Q,indicator_of_mem Q]
      have Z:0 < z t:=lt_of_lt_of_le (one_div_pos.mpr (exp_pos 1)) (thermal_lower Q)
      field_simp [Z.ne'] <;> ring
    · rw [indicator_of_notMem Q,indicator_of_notMem Q];ring
  rw [F,←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ)),intervalIntegral.integral_const_mul]
  have S:(fun t:ℝ=>plateau (g*t)*bessel0 (g*r*t))=
      fun t=>(fun x:ℝ=>plateau x*bessel0 (r*x)) (g*t):=by
    funext t;rw [show g*r*t=r*(g*t) by ring]
  rw [S]
  have B:=intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun x:ℝ=>plateau x*bessel0 (r*x)) G.ne'
  rw [mul_zero,mul_one,smul_eq_mul] at B
  rw [B]
  field_simp <;> ring
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.plateauH_norm_bound
#print axioms AdS5CFT4.Perturbative.BES.Cusp.plateauH_moment
