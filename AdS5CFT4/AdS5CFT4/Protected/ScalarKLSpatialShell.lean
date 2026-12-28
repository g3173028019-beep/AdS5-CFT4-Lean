import AdS5CFT4.Protected.ScalarKLSpatialGaussian

/-! Actual massive vacuum Euclidean kernel equals the spatial
inverse Fourier transform of the positive-energy shell at τ>0.
The two integration orders are justified by a genuine complex
L1 product bound, not formal plane-wave inversion or a Wightman
reconstruction theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Complex
open scoped RealInnerProductSpace
local instance : SFinite posMeasure:=by unfold posMeasure;infer_instance

lemma posMeasure_ne:posMeasure≠0:=by
  intro H
  have E:=congrArg (fun m:Measure ℝ=>m Set.univ) H
  simp [posMeasure,Measure.restrict_apply MeasurableSet.univ,Real.volume_Ioi] at E
lemma massive_pos(Q μ:ℝ)(hQ:0<Q)(hμ:0≤μ):0<massive Q μ:=by
  unfold massive
  apply mul_pos (by positivity)
  have I:=inverseHeat_integrable Q μ hQ hμ
  have H:∀ᵐ u ∂posMeasure,0 < inverseHeat Q μ u:=Filter.Eventually.of_forall (fun u=>Real.exp_pos _)
  apply (integral_pos_iff_support_of_nonneg_ae (H.mono (fun _ h=>h.le)) I).mpr
  have E:Function.support (inverseHeat Q μ)=ᵐ[posMeasure] Set.univ:=H.mono (fun _ h=>by simp [Function.mem_support,h.ne'])
  rw [measure_congr E];exact Measure.measure_univ_pos.mpr posMeasure_ne
lemma heat_integrable(Q μ:ℝ)(hQ:0<Q)(hμ:0≤μ):Integrable (heat Q μ) posMeasure:=by
  apply Integrable.of_integral_ne_zero
  change (∫t:ℝ in Ioi 0,heat Q μ t)≠0
  rw [←actual_massive_heat]
  exact (massive_pos Q μ hQ hμ).ne'

def momentumOsc(x p:P3):ℂ:=Complex.exp (Complex.I*(⟪x, p⟫:ℂ))
def partialRaw(τ μ:ℝ)(x:P3)(t:ℝ)(p:P3):ℂ:=
  (Real.exp (-μ*t-τ^2/(4*t))/(2*Real.sqrt π*Real.sqrt t*(2*π)^3):ℝ)*spatialOsc t x p
lemma partialRaw_norm(τ μ:ℝ)(x:P3)(t:ℝ)(ht:0<t)(p:P3):
    ‖partialRaw τ μ x t p‖=
      (Real.exp (-μ*t-τ^2/(4*t))/(2*Real.sqrt π*Real.sqrt t*(2*π)^3))*Real.exp (-t*‖p‖^2):=by
  unfold partialRaw
  rw [norm_mul,spatialOsc_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
lemma row_heat(τ μ:ℝ)(x:P3)(t:ℝ)(ht:0<t):
    (∫p:P3,partialRaw τ μ x t p)=(heat (τ^2+‖x‖^2) μ t:ℂ):=by
  unfold partialRaw
  rw [integral_const_mul,spatial_gaussian t ht x,←Complex.ofReal_mul]
  congr 1
  unfold heat
  rw [show -μ*t-(τ^2+‖x‖^2)/(4*t)=(-μ*t-τ^2/(4*t))+(-‖x‖^2/(4*t)) by ring,Real.exp_add]
  have H:=prefactor t ht
  calc _=((π/t)^(3/2:ℝ)/(2*Real.sqrt π*Real.sqrt t*(2*π)^3))*(Real.exp (-μ*t-τ^2/(4*t))*Real.exp (-‖x‖^2/(4*t))) :=by ring
       _=_:=by rw [H]
lemma row_norm(τ μ:ℝ)(x:P3)(t:ℝ)(ht:0<t):
    (∫p:P3,‖partialRaw τ μ x t p‖)=heat (τ^2) μ t:=by
  simp_rw [partialRaw_norm τ μ x t ht]
  rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
  norm_num [P3]
  have H:=prefactor t ht
  calc _=((π/t)^(3/2:ℝ)/(2*Real.sqrt π*Real.sqrt t*(2*π)^3))*Real.exp (-μ*t-τ^2/(4*t)):=by ring
       _=_:=by rw [H];rfl
theorem partial_product_integrable(τ μ:ℝ)(hτ:0<τ)(hμ:0<μ)(x:P3):
    Integrable (Function.uncurry (partialRaw τ μ x)) (posMeasure.prod (volume:Measure P3)):=by
  have M:AEStronglyMeasurable (Function.uncurry (partialRaw τ μ x)) (posMeasure.prod (volume:Measure P3)):=by
    apply Measurable.aestronglyMeasurable;unfold Function.uncurry partialRaw spatialOsc;fun_prop
  apply (integrable_prod_iff M).2
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have T:0<t:=ht
    apply Integrable.of_integral_ne_zero
    change (∫p:P3,partialRaw τ μ x t p)≠0
    rw [row_heat τ μ x t T]
    unfold heat
    positivity
  · refine (heat_integrable (τ^2) μ (by positivity) hμ.le).congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact (row_norm τ μ x t ht).symm
lemma column_shell(τ μ:ℝ)(hτ:0<τ)(hμ:0<μ)(x p:P3):
    (∫t:ℝ in Ioi 0,partialRaw τ μ x t p)=
      momentumOsc x p*(shell τ ‖p‖ μ/(2*π)^3:ℝ):=by
  have E(t:ℝ):partialRaw τ μ x t p=
      (momentumOsc x p/(2*π:ℂ)^3)*
       ((Real.exp (-(‖p‖^2+μ)*t-τ^2/(4*t))/(2*Real.sqrt π*Real.sqrt t):ℝ):ℂ):=by
    unfold partialRaw spatialOsc momentumOsc
    rw [show -(t:ℂ)*(‖p‖:ℂ)^2+I*(⟪x, p⟫:ℂ)=I*(⟪x, p⟫:ℂ)+(-(t:ℂ)*(‖p‖:ℂ)^2) by ring,Complex.exp_add]
    have H:Complex.exp (-(t:ℂ)*(‖p‖:ℂ)^2)=(Real.exp (-t*‖p‖^2):ℝ):=by
      push_cast; rfl
    rw [H]
    have J:Real.exp (-(‖p‖^2+μ)*t-τ^2/(4*t))=Real.exp (-μ*t-τ^2/(4*t))*Real.exp (-t*‖p‖^2):=by rw [←Real.exp_add];congr 1;ring
    rw [J]
    push_cast
    ring
  simp_rw [E]
  rw [integral_const_mul]
  have J:(∫t:ℝ in Ioi 0,((Real.exp (-(‖p‖^2+μ)*t-τ^2/(4*t))/(2*Real.sqrt π*Real.sqrt t):ℝ):ℂ))=
      (((∫t:ℝ in Ioi 0,Real.exp (-(‖p‖^2+μ)*t-τ^2/(4*t))/(2*Real.sqrt π*Real.sqrt t)):ℝ):ℂ):=integral_ofReal
  rw [J,actual_shell_heat τ ‖p‖ μ hτ hμ]
  push_cast
  ring
theorem genuine_spatial_shell(τ μ:ℝ)(hτ:0<τ)(hμ:0<μ)(x:P3):
    (massive (τ^2+‖x‖^2) μ:ℂ)=∫p:P3,momentumOsc x p*(shell τ ‖p‖ μ/(2*π)^3:ℝ):=by
  have E:=integral_integral_swap (partial_product_integrable τ μ hτ hμ x)
  calc _=∫t:ℝ in Ioi 0,(heat (τ^2+‖x‖^2) μ t:ℂ):=by
         rw [actual_massive_heat]
         exact integral_ofReal.symm
       _=∫t:ℝ in Ioi 0,∫p:P3,partialRaw τ μ x t p:=by
         refine integral_congr_ae ?_
         filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
         exact (row_heat τ μ x t ht).symm
       _=∫p:P3,∫t:ℝ in Ioi 0,partialRaw τ μ x t p:=E
       _=_:=by simp_rw [column_shell τ μ hτ hμ x]
#print axioms partial_product_integrable
#print axioms genuine_spatial_shell
end AdS5CFT4.Protected.ScalarKL
