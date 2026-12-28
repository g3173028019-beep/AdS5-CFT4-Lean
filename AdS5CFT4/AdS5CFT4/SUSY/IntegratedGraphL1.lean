import AdS5CFT4.SUSY.IntegratedPermutations

/-! # Transfer of absolute convergence to the two-cross-ratio chamber
Per-angle and radial absolute-integrability controls are for the original
physical radius/angle integrands; the r=1 circle is a null exception.
Both coordinate changes include their positive Jacobians. -/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedFrame
open Localization.BoxAngular Localization.BoxParameter BoxPeriod

instance : NullSingletonClass half := by unfold half;infer_instance

def ang (F:Graph) (r θ:ℝ) := r*sin θ^2/D r θ*F (D r θ) (r^2)

theorem off {u r:ℝ} (R:0≤r) (h:u∉chamber r) : K u (r^2)=0 := by
  rw [K,sqrt_eq_zero'.mpr,zero_div]
  rw [disc_domain]
  by_cases l : (1-r)^2<u
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l.le) (sub_nonpos.mpr (le_of_not_gt (fun h'↦h ⟨l,h'⟩)))
  · have z:=le_of_not_gt l
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) (sub_nonneg.mpr (z.trans _));nlinarith only [R]

theorem arow {F:Graph}{r:ℝ} (R:0<r)(h:Integrable (ang F r) angles) :
    Integrable (fun u↦K u (r^2)*F u (r^2)) half := by
  have H:IntegrableOn (fun u↦K u (r^2)*F u (r^2)) (chamber r) := by
    rw [←frame_image R,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _↦(der r θ).hasDerivWithinAt) (inj R)]
    apply (h.const_mul (4/r)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) π))] with θ hθ
    have S:=sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    change 4/r*ang F r θ=|2*r*sin θ| • (K (D r θ) (r^2)*F (D r θ) (r^2))
    rw [K,disc_eval,sqrt_sq_eq_abs,abs_of_pos (by positivity:0<2*r*sin θ),smul_eq_mul]
    unfold ang;field_simp [R.ne',(dpos hθ.1 hθ.2 r).ne'] <;> ring
  apply H.of_forall_sdiff_eq_zero measurableSet_Ioi;intro u hu
  change K u (r^2)*_=0;rw [off R.le hu.2,zero_mul]

theorem from_polar {F:Graph}
    (M:Measurable (pair F))
    (sec:∀ r:ℝ,0<r → r≠1 → Integrable (ang F r) angles)
    (rad:Integrable (fun r↦∫θ,|ang F r θ| ∂angles) half) : good F := by
  apply (integrable_prod_iff M.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))),half.ae_ne 1] with v hv h1
    change Integrable (fun u↦K u v*F u v) half
    have s:=sqrt_pos.mpr (mem_Ioi.mp hv)
    have sq:=sq_sqrt (mem_Ioi.mp hv).le
    rw [←sq];apply arow s (sec _ s _)
    intro B;rw [B] at sq;norm_num at sq;exact h1 sq.symm
  · change IntegrableOn (fun v↦∫u,‖K u v*F u v‖ ∂half) (Ioi (0:ℝ))
    rw [←square_image,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi square_deriv square_inj]
    apply (rad.const_mul 8).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with r hr
    have R:=mem_Ioi.mp hr
    have E (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) π): |ang F r θ|=r*sin θ^2/D r θ*|F (D r θ) (r^2)| := by
      rw [ang,abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg R.le (sq_nonneg _)) (dpos hθ.1 hθ.2 r).le)]
    have e:(∫θ,|ang F r θ| ∂angles)=r/4*(∫u,K u (r^2)*|F u (r^2)| ∂half) := by
      rw [←angular R];exact setIntegral_congr_fun measurableSet_Ioo (fun θ hθ↦E θ hθ)
    have I:(∫u,‖K u (r^2)*F u (r^2)‖ ∂half)=∫u,K u (r^2)*|F u (r^2)| ∂half := by
      apply setIntegral_congr_fun measurableSet_Ioi;intro u hu
      change ‖K u (r^2)*F u (r^2)‖=_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤K u (r^2) by unfold K;exact div_nonneg (sqrt_nonneg _) (mul_nonneg hu.le (sq_nonneg _)))]
    change 8*(∫θ,|ang F r θ| ∂angles)=|2*r| • _
    rw [e,abs_of_pos (mul_pos zero_lt_two R),smul_eq_mul,I];ring

#print axioms from_polar
end AdS5CFT4.SUSY.IntegratedFrame
