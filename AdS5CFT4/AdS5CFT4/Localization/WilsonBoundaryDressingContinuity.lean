import AdS5CFT4.Localization.WilsonBoundaryDressingContour
/-! The physical mirror limits use moving complex roots. On either
open component of the complement of the unit circle the literal
Cauchy transform is continuous by a genuine compact-measure DCT. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing
open CurvatureContour (z z_ne)
open SchurGas (circle)

lemma denominator_bound (x:ℂ)(t:ℝ):|‖x‖-1|≤‖x-z t‖:=by
  simpa only [z_norm] using abs_norm_sub_norm_le x (z t)
lemma density_bound(g:ℝ)(x:ℂ)(t:ℝ){δ:ℝ}(D:0<δ)(H:δ≤|‖x‖-1|):
    ‖density g x t‖≤4*π*|g|/δ:=by
  unfold density
  rw [norm_mul,norm_div,z_norm,one_div,←div_eq_inv_mul]
  have E:δ≤‖x-z t‖:=H.trans (denominator_bound _ _)
  apply (div_le_div_of_nonneg_right (L_bound _ _) (D.trans_le E).le).trans
  exact div_le_div_of_nonneg_left (by positivity) D E

lemma density_at(g:ℝ){x:ℂ}(H:‖x‖≠1)(t:ℝ):ContinuousAt (fun y:ℂ=>density g y t) x:=by
  unfold density
  exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (offCircle H t)).mul continuousAt_const

theorem P_cont(g:ℝ){x:ℂ}(H:‖x‖≠1):ContinuousAt (P g) x:=by
  let δ:ℝ:=|‖x‖-1|/2
  have δpos:0<δ:=by unfold δ;exact half_pos (abs_pos.mpr (sub_ne_zero.mpr H))
  have K:Continuous (fun y:ℂ=>|‖y‖-1|):=(continuous_norm.sub continuous_const).abs
  have S:δ < |‖x‖-1|:=by unfold δ;linarith [abs_pos.mpr (sub_ne_zero.mpr H)]
  have U:∀ᶠ y in 𝓝 x, δ < |‖y‖-1| :=K.continuousAt.eventually (lt_mem_nhds S)
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>4*π*|g|/δ)
  · filter_upwards [U] with y Y
    exact (density_cont g (by intro E;rw [E,sub_self,abs_zero] at Y;linarith)).aestronglyMeasurable
  · filter_upwards [U] with y Y
    exact ae_of_all _ (fun t=>density_bound _ _ _ δpos Y.le)
  · unfold SchurGas.circle
    exact integrable_const _
  · exact ae_of_all _ (fun t=>(density_at g H t).tendsto)

#print axioms P_cont
end AdS5CFT4.Localization.BoundaryDressing
