import AdS5CFT4.Localization.MassWilsonHessian
import AdS5CFT4.SUSY.MassFourthAverage
/-! Original N=2* mass-deformed finite-color S4 partition with a
positive exponentially bounded spectator (e.g. Wilson trace).
Reuse the true Barnes jets verified independently for the sphere.
All four derivatives are measured on the actual real mass interval;
no expansion of an unbounded Cartan integrand is assumed. -/
noncomputable section
open MeasureTheory Real Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.MassWilson
open MassAction MassLinear MassEnvelope MassHessian
open AdS5CFT4.SUSY.SphereFourth

def fourthDom{N:ℕ}(W:Test N)(s:ℝ)(x:cartan N):ℝ:=
  W.cap*exp (W.slope*size x)*major s x
def weightedZ₂{N:ℕ}(W:Test N)(s m:ℝ):ℝ:=∫x,W.w x*F2 s m x ∂weylMeasure N
def weightedZ₃{N:ℕ}(W:Test N)(s m:ℝ):ℝ:=∫x,W.w x*F3 s m x ∂weylMeasure N
def weightedZ₄{N:ℕ}(W:Test N)(s m:ℝ):ℝ:=∫x,W.w x*F4 s m x ∂weylMeasure N

theorem fourthDom_int{N:ℕ}(W:Test N)(s:ℝ):Integrable (fourthDom W s) (weylMeasure N):=by
  refine ((size_exp N (W.slope+5*C N s)).const_mul
    (W.cap*15*(1+bound N)^5*exp (5*C N s))).congr ?_
  filter_upwards with x
  unfold fourthDom major A E
  rw [mul_pow,←Real.exp_natCast_mul,
    show (5:ℕ)*(C N s*(size x+1))=5*C N s+5*C N s*size x by norm_num;ring,exp_add,
    show (W.slope+5*C N s)*size x=W.slope*size x+5*C N s*size x by ring,exp_add]
  ring

theorem fourth_envelope{N:ℕ}(W:Test N)(s:ℝ)(x:cartan N){m:ℝ}(H:m∈Icc (-1:ℝ) 1):
    ‖W.w x*F3 s m x‖≤fourthDom W s x ∧ ‖W.w x*F4 s m x‖≤fourthDom W s x:=by
  obtain ⟨P,Q⟩:=moments_bound s x H
  have K:0≤W.cap*exp (W.slope*size x):=(W.positive x).le.trans (W.bound x)
  unfold fourthDom
  simp only [norm_mul,Real.norm_eq_abs (W.w x),abs_of_pos (W.positive x)]
  exact ⟨mul_le_mul (W.bound x) P (norm_nonneg _) K,mul_le_mul (W.bound x) Q (norm_nonneg _) K⟩

private theorem weighted_diff{N:ℕ}(W:Test N)(f g:ℝ→cartan N→ℝ)(e h:cartan N→ℝ)
    (me:∀t,Measurable (f t))(mg:∀t,Measurable (g t))
    (ie:Integrable e (weylMeasure N))(ih:Integrable h (weylMeasure N))
    (B:∀t∈Icc (-1:ℝ) 1,∀x,‖W.w x*f t x‖≤e x)
    (C:∀t∈Icc (-1:ℝ) 1,∀x,‖W.w x*g t x‖≤h x)
    (D:∀x t,HasDerivAt (fun y↦f y x) (g t x) t) {m:ℝ}(hm:m∈Ioo (-1:ℝ) 1):
    HasDerivAt (fun z↦∫x,W.w x*f z x ∂weylMeasure N) (∫x,W.w x*g m x ∂weylMeasure N) m:=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hm.1 hm.2)
    (Eventually.of_forall (fun z↦(W.measurable.mul (me z)).aestronglyMeasurable))
    (ie.mono' (W.measurable.mul (me m)).aestronglyMeasurable (Eventually.of_forall (B m (Ioo_subset_Icc_self hm))))
    (W.measurable.mul (mg m)).aestronglyMeasurable (Eventually.of_forall (fun x z hz↦C z hz x))
    ih (Eventually.of_forall fun x z _↦(D x z).const_mul (W.w x))).2

theorem d_weightedZ₁{N:ℕ}(W:Test N)(s:ℝ){m:ℝ}(hm:m∈Ioo (-1:ℝ) 1):
    HasDerivAt (weightedZ1 W s) (weightedZ₂ W s m) m:=
  weighted_diff W (F1 s) (F2 s) (wdom W s) (wdom W s)
    (fun t↦(insertion_meas N s t).2.1) (fun t↦(insertion_meas N s t).2.2)
    (dom_integrable W s) (dom_integrable W s)
    (fun _ h x↦(weighted_envelope W s x h).2.1) (fun _ h x↦(weighted_envelope W s x h).2.2) (d1 s) hm

theorem d_weightedZ₂{N:ℕ}(W:Test N)(s:ℝ){m:ℝ}(hm:m∈Ioo (-1:ℝ) 1):
    HasDerivAt (weightedZ₂ W s) (weightedZ₃ W s m) m:=
  weighted_diff W (F2 s) (F3 s) (wdom W s) (fourthDom W s)
    (fun t↦(insertion_meas N s t).2.2) (meas_F3 N s)
    (dom_integrable W s) (fourthDom_int W s)
    (fun _ h x↦(weighted_envelope W s x h).2.2) (fun _ h x↦(fourth_envelope W s x h).1) (dF2 s) hm

theorem d_weightedZ₃{N:ℕ}(W:Test N)(s:ℝ){m:ℝ}(hm:m∈Ioo (-1:ℝ) 1):
    HasDerivAt (weightedZ₃ W s) (weightedZ₄ W s m) m:=
  weighted_diff W (F3 s) (F4 s) (fourthDom W s) (fourthDom W s)
    (meas_F3 N s) (meas_F4 N s) (fourthDom_int W s) (fourthDom_int W s)
    (fun _ h x↦(fourth_envelope W s x h).1) (fun _ h x↦(fourth_envelope W s x h).2) (dF3 s) hm

theorem weighted₂_zero{N:ℕ}(W:Test N)(s:ℝ):
    weightedZ₂ W s 0=∫x,W.w x*insert s x ∂weylMeasure N:=by
  simp [weightedZ₂,F2,F]
theorem weighted₃_zero{N:ℕ}(W:Test N)(s:ℝ):weightedZ₃ W s 0=0:=by
  simp [weightedZ₃,F3,F]
theorem weighted₄_zero{N:ℕ}(W:Test N)(s:ℝ):
    weightedZ₄ W s 0=∫x,W.w x*(3*(insert s x)^2+L4 s x 0) ∂weylMeasure N:=by
  simp [weightedZ₄,F4,F]

#print axioms d_weightedZ₃
#print axioms weighted₄_zero
end AdS5CFT4.Localization.MassWilson
