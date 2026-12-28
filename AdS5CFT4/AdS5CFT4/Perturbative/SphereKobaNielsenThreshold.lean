import AdS5CFT4.Perturbative.SphereKobaNielsenReal
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Exact UV and IR thresholds in genuine two-dimensional
complex area, including the endpoints where logarithmic
divergence excludes the closed convergence boundary. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Sphere
open Real MeasureTheory Set Metric

theorem radial_UV(r R:ℝ)(hR:0<R):
    IntegrableOn (fun z:ℂ=>‖z‖^r) (ball 0 R) ↔ -2<r:=by
  rw [integrableOn_fun_norm_addHaar (volume:Measure ℂ) (f:=fun x:ℝ=>x^r) (r:=R),Complex.finrank_real_complex]
  norm_num
  have E:EqOn (fun y:ℝ=>y * y^r) (fun y=>y^(1+r)) (Ioo 0 R):=by
    intro y hy
    change y*y^r=y^(1+r)
    calc _=y^(1:ℝ)*y^r:=by rw [Real.rpow_one]
         _=_:=(Real.rpow_add hy.1 _ _).symm
  rw [integrableOn_congr_fun E measurableSet_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h <;> linarith

def exterior(R:ℝ):Set ℂ:={z|R<‖z‖}

theorem radial_IR(r R:ℝ)(hR:0<R):
    IntegrableOn (fun z:ℂ=>‖z‖^r) (exterior R) ↔ r< -2:=by
  have H:MeasurableSet (exterior R):=measurableSet_lt measurable_const continuous_norm.measurable
  rw [←integrable_indicator_iff H]
  have E:(exterior R).indicator (fun z:ℂ=>‖z‖^r)=(fun z:ℂ=>(Ioi R).indicator (fun x:ℝ=>x^r) ‖z‖):=by
    funext z
    by_cases h:R<‖z‖ <;> simp [exterior,indicator,h]
  rw [E,integrable_fun_norm_addHaar (volume:Measure ℂ),Complex.finrank_real_complex]
  norm_num
  have J:EqOn (fun y:ℝ=>y * (Ioi R).indicator (fun x:ℝ=>x^r) y)
      ((Ioi R).indicator (fun y:ℝ=>y^(1+r))) (Ioi 0):=by
    intro y hy
    by_cases h:R<y
    · have hm:y∈Ioi R:=h
      change y*(Ioi R).indicator (fun x:ℝ=>x^r) y=(Ioi R).indicator (fun y:ℝ=>y^(1+r)) y
      simp only [indicator_of_mem hm]
      calc _=y^(1:ℝ)*y^r:=by rw [Real.rpow_one]
           _=_:=(Real.rpow_add hy _ _).symm
    · simp [indicator,h]
  rw [integrableOn_congr_fun J measurableSet_Ioi,integrableOn_iff_integrable_of_support_subset]
  · rw [integrable_indicator_iff measurableSet_Ioi,integrableOn_Ioi_rpow_iff hR]
    constructor <;> intro h <;> linarith
  · intro x hx
    have B:x∈Ioi R:=by
      by_contra h
      exact hx (indicator_of_notMem h _)
    exact lt_trans hR B

lemma kernel_radial(a b:ℝ)(z:ℂ):
    knKernel a b z=‖z‖^(2*(a-1))*‖z-1‖^(2*(b-1)):=by
  unfold knKernel
  rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg z),
    ←Real.rpow_mul (norm_nonneg (z-1))]
  norm_num

lemma interval_pow_lower(r x:ℝ)(h1:1/2≤x)(h2:x≤3/2):
    0<min ((1/2:ℝ)^r) ((3/2:ℝ)^r) ∧
    min ((1/2:ℝ)^r) ((3/2:ℝ)^r)≤x^r:=by
  constructor
  · exact lt_min (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos (by norm_num) _)
  by_cases h:0≤r
  · exact (min_le_left _ _).trans (rpow_le_rpow (by norm_num) h1 h)
  · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos (by linarith) h2 (le_of_not_ge h))

theorem kn_UV_zero(a b:ℝ)(I:Integrable (knKernel a b)):0<a:=by
  let C:=min ((1/2:ℝ)^(2*(b-1))) ((3/2:ℝ)^(2*(b-1)))
  have hC:0<C:=(interval_pow_lower (2*(b-1)) 1 (by norm_num) (by norm_num)).1
  have H:IntegrableOn (fun z:ℂ=>C*‖z‖^(2*(a-1))) (ball 0 (1/2)):=by
    apply I.integrableOn.mono'
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have B:‖z‖<1/2:=by simpa [mem_ball] using hz
      have B1:1/2≤‖z-1‖:=by
        have Q:=norm_sub_norm_le (1:ℂ) z
        rw [norm_one,norm_sub_rev] at Q
        linarith
      have B2:‖z-1‖≤3/2:=by
        have Q:=norm_sub_le z (1:ℂ)
        rw [norm_one] at Q
        linarith
      have P: C≤‖z-1‖^(2*(b-1)):=(interval_pow_lower _ _ B1 B2).2
      rw [kernel_radial,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      calc _ ≤ ‖z-1‖^(2*(b-1))*‖z‖^(2*(a-1)):=mul_le_mul_of_nonneg_right P (by positivity)
           _=_:=mul_comm _ _
  have J:=H.const_mul C⁻¹
  have K:IntegrableOn (fun z:ℂ=>‖z‖^(2*(a-1))) (ball 0 (1/2)):=by
    simpa only [IntegrableOn,←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul] using J
  have Q : -2<2*(a-1) :=(radial_UV _ _ (by norm_num)).mp K
  linarith

theorem kn_swap(a b:ℝ)(z:ℂ):knKernel a b (1-z)=knKernel b a z:=by
  unfold knKernel
  rw [norm_sub_rev (1:ℂ) z,show 1-z-1=-z by ring,norm_neg,mul_comm]

theorem kn_UV_one(a b:ℝ)(I:Integrable (knKernel a b)):0<b:=by
  have H:Integrable (knKernel b a):=by
    simpa only [Function.comp_def,kn_swap] using
      (volume:Measure ℂ).measurePreserving_sub_left 1 |>.integrable_comp_of_integrable I
  exact kn_UV_zero b a H

theorem kn_IR(a b:ℝ)(I:Integrable (knKernel a b)):a+b<1:=by
  let C:=min ((1/2:ℝ)^(2*(b-1))) ((3/2:ℝ)^(2*(b-1)))
  have hC:0<C:=(interval_pow_lower (2*(b-1)) 1 (by norm_num) (by norm_num)).1
  have H:IntegrableOn (fun z:ℂ=>C*‖z‖^(2*(a+b)-4)) (exterior 2):=by
    apply I.integrableOn.mono'
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem (show MeasurableSet (exterior 2) from measurableSet_lt measurable_const continuous_norm.measurable)] with z hz
      have B:2<‖z‖:=hz
      have P:0<‖z‖:=by linarith
      have B1:1/2≤‖z-1‖/‖z‖:=by
        apply (le_div_iff₀ P).2
        linarith [norm_sub_norm_le z (1:ℂ),norm_one (α:=ℂ)]
      have B2:‖z-1‖/‖z‖≤3/2:=by
        apply (div_le_iff₀ P).2
        linarith [norm_sub_le z (1:ℂ),norm_one (α:=ℂ)]
      have T:C≤(‖z-1‖/‖z‖)^(2*(b-1)):=(interval_pow_lower _ _ B1 B2).2
      have E:‖z-1‖=(‖z-1‖/‖z‖)*‖z‖:=(div_mul_cancel₀ _ P.ne').symm
      have K:knKernel a b z=(‖z-1‖/‖z‖)^(2*(b-1))*‖z‖^(2*(a+b)-4):=by
        rw [kernel_radial]
        conv_lhs => rhs; rw [E,Real.mul_rpow (by positivity) (norm_nonneg z)]
        rw [show 2*(a+b)-4=2*(a-1)+2*(b-1) by ring,Real.rpow_add P]
        ring
      rw [K,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right T (by positivity)
  have J:=H.const_mul C⁻¹
  have K:IntegrableOn (fun z:ℂ=>‖z‖^(2*(a+b)-4)) (exterior 2):=by
    simpa only [IntegrableOn,←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul] using J
  have Q:2*(a+b)-4< -2:=(radial_IR _ _ (by norm_num)).mp K
  linarith

theorem kn_absolute_iff(a b:ℝ):
    Integrable (knKernel a b) ↔ 0<a ∧ 0<b ∧ a+b<1:=
  ⟨fun I=>⟨kn_UV_zero a b I,kn_UV_one a b I,kn_IR a b I⟩,
    fun h=>kn_absolute a b h.1 h.2.1 h.2.2⟩
#print axioms radial_UV
#print axioms radial_IR
#print axioms kn_absolute_iff
end AdS5CFT4.Perturbative.Sphere
