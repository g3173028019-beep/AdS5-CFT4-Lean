import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! # Real-contour periods for the leading finite-size Konishi integral

All momentum integrations use the real Lebesgue measure dq/(2π).
Finite symmetric intervals justify linear operations even on intermediate
primitive terms. A continuous, single-sign integrand with such a finite
limit is genuinely integrable, not only principal-value integrable. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi
open Real Filter MeasureTheory
open scoped Topology Interval
set_option linter.unusedSimpArgs false

def cutoff (f : ℝ→ℝ) (R : ℝ) :=(∫q in -R..R,f q)/(2*π)
def Period (f : ℝ→ℝ) (v : ℝ) :=Continuous f ∧ Tendsto (cutoff f) atTop (𝓝 v)

theorem Period.add {f g : ℝ→ℝ} {x y : ℝ} (F : Period f x) (G : Period g y) :
    Period (fun q=>f q+g q) (x+y):=by
  refine ⟨F.1.add G.1,(F.2.add G.2).congr (fun R=>?_)⟩;unfold cutoff
  rw [intervalIntegral.integral_add (F.1.intervalIntegrable _ _) (G.1.intervalIntegrable _ _)];ring

theorem Period.scale {f : ℝ→ℝ} {v : ℝ} (F : Period f v) (a : ℝ) :
    Period (fun q=>a*f q) (a*v):=by
  refine ⟨F.1.const_mul a,(F.2.const_mul a).congr (fun R=>?_)⟩
  simp only [cutoff,intervalIntegral.integral_const_mul];ring

theorem Period.congr {f g : ℝ→ℝ} {x y : ℝ} (F : Period f x) (P : ∀t,f t=g t) (X : x=y) :
    Period g y:=(funext P) ▸ X ▸ F

theorem byPrimitive {f G : ℝ→ℝ} (F : Continuous f) (D : ∀q,HasDerivAt G (f q) q) {a b : ℝ}
    (A : Tendsto G atBot (𝓝 a)) (B : Tendsto G atTop (𝓝 b)) : Period f ((b-a)/(2*π)):=by
  refine ⟨F,((B.sub (A.comp (tendsto_neg_atTop_atBot (G:=ℝ)))).div_const _).congr (fun R=>?_)⟩
  unfold cutoff;rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (F.intervalIntegrable _ _)]
  rfl

theorem actual_integral {f : ℝ→ℝ} {z : ℝ} (F : Period f z) (S : ∀q,f q≤0) :
    Integrable f ∧ (∫ q : ℝ,f q)/(2*π)=z:=by
  have H : Tendsto (fun R=>∫q in -R..R,‖f q‖) atTop (𝓝 (-(z*(2*π)))):=by
    apply ((F.2.mul_const (2*π)).neg).congr
    intro R;unfold cutoff;rw [div_mul_cancel₀ _ (by positivity : 2*π≠0)]
    rw [←intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun q _=>by rw [Real.norm_eq_abs,abs_of_nonpos (S q)])
  have I : Integrable f:=integrable_of_intervalIntegral_norm_tendsto _ (fun R=>F.1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (tendsto_neg_atTop_atBot (G:=ℝ)) tendsto_id H
  refine ⟨I,?_⟩
  exact tendsto_nhds_unique ((intervalIntegral_tendsto_integral I (tendsto_neg_atTop_atBot (G:=ℝ)) tendsto_id).div_const _) F.2

def lor (a h q : ℝ) :=(q-a)^2+h^2
theorem lor_pos (a q : ℝ) {h : ℝ} (H : 0<h) : 0<lor a h q:=by unfold lor;positivity

theorem shifted {h : ℝ} (H : 0<h) (a : ℝ) : Period (fun q=>1/lor a h q) (1/(2*h)):=by
  let U:=fun q=>arctan ((q-a)/h)/h
  have G (q : ℝ) : HasDerivAt U (1/lor a h q) q:=by
    apply ((((hasDerivAt_arctan _).comp q (((hasDerivAt_id q).sub_const a).div_const h)).div_const h)).congr_deriv
    unfold lor;simp only [id_eq];field_simp [H.ne'];ring
  have O : Tendsto (fun q=>(q-a)/h) atTop atTop:=by simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right _ (-a) tendsto_id).atTop_div_const H
  have I : Tendsto (fun q=>(q-a)/h) atBot atBot:=by simpa [sub_eq_add_neg] using (tendsto_atBot_add_const_right _ (-a) tendsto_id).atBot_div_const H
  have F:=byPrimitive (f:=fun q=>1/lor a h q) (by unfold lor;fun_prop (disch:=intro t;positivity)) G
    (((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp I).div_const h)
    (((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp O).div_const h)
  exact F.congr (fun _=>rfl) (by field_simp [H.ne',pi_ne_zero];ring)

end AdS5CFT4.Perturbative.Konishi
#print axioms AdS5CFT4.Perturbative.Konishi.actual_integral
#print axioms AdS5CFT4.Perturbative.Konishi.shifted
