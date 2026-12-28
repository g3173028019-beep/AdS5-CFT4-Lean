import AdS5CFT4.SUSY.FoldedGraph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Position-to-cross-ratio Jacobian for the integrated bootstrap
At fixed radius, substitution u=1+r²−2r cos θ converts the full S³ angular
weight into the square root of −λ(1,u,v); its zeros encode the true
Euclidean triangle domain. The successive v=r² substitution gives a
symmetric, positive measure on the two independent Euclidean distances.
-/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedFrame
open Localization.BoxAngular Localization.BoxParameter BoxPeriod

def disc (u v:ℝ) := 4*v-(1+v-u)^2
def K (u v:ℝ) := sqrt (disc u v)/(u*v)
def half : Measure ℝ := volume.restrict (Ioi 0)
def chamber (r:ℝ) := Ioo ((1-r)^2) ((1+r)^2)

theorem d_sym (u v:ℝ) : disc u v=disc v u := by unfold disc;ring
theorem K_sym (u v:ℝ) : K u v=K v u := by unfold K;rw [d_sym,mul_comm]
theorem disc_eval (r θ:ℝ) : disc (D r θ) (r^2)=(2*r*sin θ)^2 := by
  unfold disc D;linear_combination -4*r^2*(sin_sq_add_cos_sq θ)
theorem disc_domain (u r:ℝ) : disc u (r^2)=(u-(1-r)^2)*((1+r)^2-u) := by unfold disc;ring

theorem frame_image {r:ℝ} (R:0<r) : D r '' Ioo 0 π=chamber r := by
  ext u;constructor
  · rintro ⟨θ,hθ,rfl⟩
    have H:=cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) hθ.2.le hθ.1
    have T:=cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (le_refl π) hθ.2
    rw [cos_zero] at H;rw [cos_pi] at T
    unfold chamber D;constructor <;> nlinarith only [mul_pos R (sub_pos.mpr H),mul_pos R (sub_pos.mpr T)]
  · intro hu;obtain ⟨A,B⟩:=hu
    let c:=(1+r^2-u)/(2*r)
    have lo:-1<c := by apply (lt_div_iff₀ (by positivity:0<2*r)).mpr;nlinarith only [B]
    have hi:c<1 := by apply (div_lt_iff₀ (by positivity:0<2*r)).mpr;nlinarith only [A]
    refine ⟨arccos c,⟨arccos_pos.mpr hi,arccos_lt_pi.mpr lo⟩,?_⟩
    unfold D;rw [cos_arccos lo.le hi.le];unfold c;field_simp;ring

theorem inj {r:ℝ} (R:0<r) : InjOn (D r) (Ioo 0 π) := by
  intro x hx y hy e
  apply strictAntiOn_cos.injOn ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩
  unfold D at e
  apply (mul_left_cancel₀ (a:=2*r) (by positivity:2*r≠0))
  linarith only [e]

theorem der (r θ:ℝ) : HasDerivAt (D r) (2*r*sin θ) θ := by
  have H:=(((hasDerivAt_cos θ).const_mul (2*r)).const_sub 1).add_const (r^2)
  exact H.congr_deriv (by ring)

theorem angular {r:ℝ} (R:0<r) (F:ℝ→ℝ) :
    (∫ θ,r*sin θ^2/D r θ*F (D r θ) ∂angles)= (r/4)*∫ u,K u (r^2)*F u ∂half := by
  have out (u:ℝ) (h:u∈Ioi (0:ℝ) \ chamber r) : K u (r^2)*F u=0 := by
    have B : (1-r)^2≤(1+r)^2 := by nlinarith
    have V : disc u (r^2)≤0 := by
      rw [disc_domain]
      by_cases L:(1-r)^2<u
      · have z:(1+r)^2≤u := le_of_not_gt (fun H↦h.2 ⟨L,H⟩)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr L.le) (sub_nonpos.mpr z)
      · have z:=le_of_not_gt L
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) (sub_nonneg.mpr (z.trans B))
    simp [K,sqrt_eq_zero'.mpr V]
  have sub:chamber r ⊆ Ioi 0 := fun u hu↦lt_of_le_of_lt (sq_nonneg _) hu.1
  unfold half
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi sub out,←frame_image R,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun θ _↦(der r θ).hasDerivWithinAt) (inj R),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo;intro θ hθ
  have S:=sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  change r*sin θ^2/D r θ*F (D r θ)=(r/4)*(|2*r*sin θ| • (K (D r θ) (r^2)*F (D r θ)))
  rw [K,disc_eval,sqrt_sq_eq_abs,abs_of_pos (by positivity:0<2*r*sin θ),smul_eq_mul]
  field_simp [R.ne',(dpos hθ.1 hθ.2 r).ne'] <;> ring

#print axioms angular
end AdS5CFT4.SUSY.IntegratedFrame
