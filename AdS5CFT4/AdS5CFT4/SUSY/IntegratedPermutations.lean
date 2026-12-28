import AdS5CFT4.SUSY.IntegratedMeasure

/-! # External permutations of the actual integrated graph density
Translation of the Euclidean cross-ratio variable swaps u and v.
Inversion sends (u,v) to (u/v,1/v), with the complete Jacobian.
The graph itself need not be symmetric; these are identities between
different integrated external orderings. -/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedFrame

instance : SigmaFinite half := by unfold half;infer_instance

abbrev Graph := ℝ→ℝ→ℝ
def pair (F:Graph) (x:ℝ×ℝ) := K x.2 x.1*F x.2 x.1
def good (F:Graph) := Integrable (pair F) (half.prod half)
def sw (F:Graph) (u v:ℝ) := F v u
def iv (F:Graph) (u v:ℝ) := v⁻¹*F (u/v) v⁻¹
def row (F:Graph) (v:ℝ) := ∫u,K u v*F u v ∂half

theorem swap_ok {F:Graph} (I:good F) : good (sw F) := by
  apply I.swap.congr;apply ae_of_all;intro x
  change K x.1 x.2*F x.1 x.2=K x.2 x.1*F x.1 x.2;rw [K_sym]
theorem swap_period {F:Graph} (I:good F) : period (sw F)=period F := by
  have T:=integral_integral_swap I (f:=fun v u↦K u v*F u v)
  unfold period sw;rw [T];simp_rw [K_sym]
private theorem dil_image {v:ℝ} (V:0<v) : (fun u:ℝ↦v*u) '' Ioi 0=Ioi 0 := by
  ext b;constructor
  · rintro ⟨x,h,rfl⟩;change 0<x at h;exact mul_pos V h
  · intro h;change 0<b at h;exact ⟨b/v,div_pos h V,by field_simp⟩

theorem K_scaled {v:ℝ}(V:0<v)(u:ℝ) : K (v*u) v = (v^2)⁻¹*K u v⁻¹ := by
  have H:=K_inv (v*u) v V
  rw [mul_div_cancel_left₀ _ V.ne'] at H;rw [H];field_simp
theorem inv_row (F:Graph){v:ℝ}(V:0<v) : row (iv F) v=(v^2)⁻¹*row F v⁻¹ := by
  unfold row half;conv_lhs => rw [←dil_image V,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f':=fun _↦v) (fun u _↦by simpa using ((hasDerivAt_id' u).const_mul v).hasDerivWithinAt)
     (mul_right_injective₀ V.ne').injOn]
  rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro u _
  change |v| • (K (v*u) v*iv F (v*u) v) = _
  rw [abs_of_pos V,smul_eq_mul,K_scaled V,iv,mul_div_cancel_left₀ _ V.ne'];field_simp

private theorem invert_image : (fun v:ℝ ↦ v⁻¹) '' Ioi 0=Ioi 0 := by
  ext b;constructor
  · rintro ⟨x,h,rfl⟩;change 0<x at h;exact inv_pos.mpr h
  · intro h;change 0<b at h;exact ⟨b⁻¹,inv_pos.mpr h,inv_inv b⟩

theorem inv_period (F:Graph) : period (iv F)=period F := by
  change (∫v,row (iv F) v ∂half)=∫v,row F v ∂half
  unfold half;conv_rhs => rw [←invert_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
     (f':=fun x:ℝ↦-(x^2)⁻¹) (fun x h↦(hasDerivAt_inv (ne_of_gt (mem_Ioi.mp h))).hasDerivWithinAt) inv_injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi;intro v hv
  change row (iv F) v = |-(v^2)⁻¹| • row F v⁻¹
  rw [inv_row F hv,abs_neg,abs_of_nonneg (by positivity:0≤(v^2)⁻¹),smul_eq_mul]

#print axioms inv_period
end AdS5CFT4.SUSY.IntegratedFrame
