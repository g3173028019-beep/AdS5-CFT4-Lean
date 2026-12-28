import AdS5CFT4.Localization.BPSTContactBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Absolute convergence of the complete separated one-instanton shape
Both the physical center and size range are unbounded. The sixteen
fermions' genuine top wedge removes all size and center dependence of
the remaining polarization tensor, but not of the instanton profiles. -/
open Real MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BPSTContact
open AdS5CFT4.Protected.Witten BPSTContactBounds BPSTBerezin
def integrand (x:J→E4) (z:ℝ):=sliced x z/z^5
theorem measurable_slice (x:J→E4) : Measurable (sliced x) := by
  apply StronglyMeasurable.measurable;apply StronglyMeasurable.integral_prod_right;apply Measurable.stronglyMeasurable
  unfold Function.uncurry product k;fun_prop
theorem nonnegative (x:J→E4) (z:ℝ) : 0≤sliced x z := by
  apply integral_nonneg;intro a;unfold product;apply Finset.prod_nonneg;intro i _;unfold k;positivity
theorem convergent {δ:ℝ} (d:0<δ) (x:J→E4) (hs:BPSTContactBounds.separated x δ) :
    IntegrableOn (integrand x) (Ioi 0) := by
  have M : Measurable (integrand x):=(measurable_slice x).div (measurable_id.pow_const 5)
  have L:IntegrableOn (integrand x) (Ioc 0 1) := by
    have P:IntegrableOn (fun z:ℝ ↦z^55) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp ((continuous_id.pow 55).intervalIntegrable 0 1)
    apply (P.const_mul ((16*(π^2/6))/δ^120)).mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [integrand,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (nonnegative x z) (pow_nonneg hz.1.le _))]
    calc sliced x z/z^5 ≤ ((z^4/δ^8)^15*(16*(π^2/6)))/z^5 :=
           div_le_div_of_nonneg_right (slice_uv hz.1 d x hs) (pow_nonneg hz.1.le _)
         _ = _ := by field_simp [hz.1.ne',d.ne'] <;>ring
  have R:IntegrableOn (integrand x) (Ioi 1) := by
    have P:=integrableOn_Ioi_rpow_of_lt (by norm_num : (-65:ℝ)< -1) zero_lt_one
    apply (P.const_mul (π^2/6)).mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have h:0<z:=zero_lt_one.trans hz
    rw [integrand,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (nonnegative x z) (pow_nonneg h.le _))]
    calc sliced x z/z^5 ≤ ((1/z^4)^15*(π^2/6))/z^5 :=
           div_le_div_of_nonneg_right (slice_ir h x) (pow_nonneg h.le _)
         _ = _ := by rw [Real.rpow_neg h.le,show (65:ℝ)=(65:ℕ) by norm_num,Real.rpow_natCast];field_simp [h.ne'] <;>ring
  apply (L.union R).mono_set
  intro z hz;by_cases t:z≤1;exact Or.inl ⟨hz,t⟩;exact Or.inr (lt_of_not_ge t)
theorem strict_slice {z:ℝ} (h:0<z) (x:J→E4) : 0<sliced x z := by
  apply integral_pos_of_integrable_nonneg_ne_zero (f:=product x z) (x:=0) _ (kprodL h x) (fun a ↦(Finset.prod_nonneg fun i _↦(pos h (x i) a).le))
    (Finset.prod_pos (fun i _↦pos h (x i) 0)).ne'
  unfold product k;fun_prop (disch:=intros;positivity)
def pol (x:J→E4) : ℂ := ∏A:Fin 4,(BPSTBerezin.separated (lower (fun i j ↦x i j) A) (upper (fun i j ↦x i j) A)).det
def measuredInsert (z:ℝ) (a:E4) (x:J→E4) : ℂ := insert z (fun j ↦a j) (fun i j ↦x i j) (fun i ↦ ((48*k z (x i) a:ℝ):ℂ))
theorem measured {z:ℝ} (h:0<z) (a:E4) (x:J→E4) :
    measuredInsert z a x = (48:ℂ)^16*(product x z a:ℂ)*pol x := by
  unfold measuredInsert;rw [sixteen h];unfold product pol
  push_cast;simp_rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,show Fintype.card J=16 by decide]
/-- Center and size integration after actual top-wedge saturation, up to the external
semiclassical path-integral normalization; full k-instanton physics is not used. -/
theorem full_shape {δ:ℝ} (d:0<δ) (x:J→E4) (hs:BPSTContactBounds.separated x δ) :
    (∫z in Ioi (0:ℝ), (∫a:E4,measuredInsert z a x)/(z^5:ℝ)) =
      (48:ℂ)^16*(∫z in Ioi (0:ℝ),integrand x z:ℝ)*pol x ∧ IntegrableOn (integrand x) (Ioi 0) := by
  refine ⟨?_,convergent d x hs⟩
  calc _ = ∫z in Ioi (0:ℝ),((48:ℂ)^16*pol x)*(integrand x z:ℂ) := by
            apply setIntegral_congr_fun measurableSet_Ioi;intro z hz
            have G (a:E4):measuredInsert z a x=((48:ℂ)^16*pol x)*(product x z a:ℂ) := by rw [measured hz];ring
            simp_rw [G,integral_const_mul,integral_complex_ofReal]
            unfold integrand sliced;push_cast;ring
       _ = _ := by rw [integral_const_mul,integral_complex_ofReal];ring
#print axioms convergent
#print axioms full_shape
end AdS5CFT4.Localization.BPSTContact

