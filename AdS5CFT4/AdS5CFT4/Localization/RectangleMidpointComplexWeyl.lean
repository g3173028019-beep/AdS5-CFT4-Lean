import AdS5CFT4.Localization.RectangleMidpointComplexOrbit
import AdS5CFT4.Localization.RectangleMidpointWeyl
import AdS5CFT4.Localization.MassWilsonCircle
/-! Real original complex integrated rectangular contribution for any
real integrable mark in the genuine Gaussian Weyl measure. In particular
the actual full and centered circular Wilson marks are integrable
without truncating the Cartan collision set. -/
noncomputable section
open Complex Real Finset MeasureTheory Filter
namespace AdS5CFT4.Localization.RectangleMidpoint
open RectangleRank MassWilson MassLinear

theorem actual_complex_ae{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q){s:ℝ}(S:s≠0):
    (fun x:cartan N↦∑i:Fin N,residueRank p q (scale s x) i)=ᵐ[weylMeasure N]
      (fun x:cartan N↦(smoothReadout p q (scale s x):ℂ)):=by
  filter_upwards [regular_scaled N S] with x H
  exact full_orbit_readout P Q _ H

theorem real_weighted_integrable{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q)(s:ℝ)(w:cartan N→ℝ)
    (W:Integrable w (weylMeasure N)):
    Integrable (fun x:cartan N↦w x*smoothReadout p q (scale s x)) (weylMeasure N):=by
  let K := (|(coeff p q).re| *((factorBound (width p q) (strength p q))^N*|strength p q| *(N*Real.pi/(width p q)))+
        |(corr p q/(2*(strength p q:ℂ))).re| *(64*(width p q)*|strength p q| *(localFactorBound (width p q) (strength p q))^N*(N*Real.pi/(width p q)^3)))/(2*Real.pi)
  have M := (readout_measurable N P Q).aestronglyMeasurable.comp_measurable (continuous_scale N s).measurable
  apply (W.norm.const_mul K).mono' (W.aestronglyMeasurable.mul M)
  filter_upwards with x
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_comm _ _ ▸ mul_le_mul_of_nonneg_right (readout_uniform P Q (scale s x)) (abs_nonneg (w x)))

theorem actual_complex_weighted{N:ℕ}{p q:ℝ}(P:0<p)(Q:0<q){s:ℝ}(S:s≠0)(w:cartan N→ℝ)
    (W:Integrable w (weylMeasure N)):
    Integrable (fun x:cartan N↦(w x:ℂ)*(∑i:Fin N,residueRank p q (scale s x) i)) (weylMeasure N) ∧
    (∫x:cartan N,(w x:ℂ)*(∑i:Fin N,residueRank p q (scale s x) i) ∂weylMeasure N)=
      ((∫x:cartan N,w x*smoothReadout p q (scale s x) ∂weylMeasure N):ℂ):=by
  have E:(fun x:cartan N↦(w x:ℂ)*(∑i:Fin N,residueRank p q (scale s x) i))=ᵐ[weylMeasure N]
      (fun x:cartan N↦((w x*smoothReadout p q (scale s x):ℝ):ℂ)):=by
    filter_upwards [actual_complex_ae (N:=N) P Q S] with x H
    dsimp at H
    rw [H,Complex.ofReal_mul]
  have J := Complex.ofRealCLM.integrable_comp (real_weighted_integrable P Q s w W)
  exact ⟨J.congr E.symm,(integral_congr_ae E).trans integral_ofReal⟩

theorem circle_integrable{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ):
    Integrable (traceCircle (N:=N) b t) (weylMeasure N):=by
  apply (size_exp N (2*|t|)).mono' (trace_meas b t).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (trace_positive N0 b t x)]
  exact trace_bound N0 b t x

theorem actual_complex_wilson{N:ℕ}(N0:0<N){p q:ℝ}(P:0<p)(Q:0<q){s:ℝ}(S:s≠0)(b:Bool)(t:ℝ):
    Integrable (fun x:cartan N↦(traceCircle b t x:ℂ)*(∑i:Fin N,residueRank p q (scale s x) i)) (weylMeasure N) ∧
    (∫x:cartan N,(traceCircle b t x:ℂ)*(∑i:Fin N,residueRank p q (scale s x) i) ∂weylMeasure N)=
      ((∫x:cartan N,traceCircle b t x*smoothReadout p q (scale s x) ∂weylMeasure N):ℂ):=
  actual_complex_weighted P Q S _ (circle_integrable N0 b t)
#print axioms actual_complex_wilson
end AdS5CFT4.Localization.RectangleMidpoint
