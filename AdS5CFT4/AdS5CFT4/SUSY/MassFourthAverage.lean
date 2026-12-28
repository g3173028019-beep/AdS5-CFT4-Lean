import AdS5CFT4.SUSY.MassFourthEnvelope

/-! # Four differentiation-under-integral steps for the original ensemble
The second mass derivative is promoted to a neighborhood derivative;
the next two use the eigenvalue-independent-in-mass Gaussian majorant. -/
open MeasureTheory Real Set Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.SphereFourth
open AdS5CFT4.Localization Localization.MassHessian Localization.MassKernel Localization.MassAction
open Localization.MassCurvature Localization.MassEnvelope

def Z₂ (N:ℕ)(s m:ℝ):=∫x,F2 s m x ∂weylMeasure N
def Z₃ (N:ℕ)(s m:ℝ):=∫x,F3 s m x ∂weylMeasure N
def Z₄ (N:ℕ)(s m:ℝ):=∫x,F4 s m x ∂weylMeasure N

@[fun_prop] theorem meas_k1:Measurable K1:=(continuous_iff_continuousAt.mpr (fun z↦(dK1 z).continuousAt)).measurable
@[fun_prop] theorem meas_k2:Measurable K2:=by
  convert measurable_deriv K1 using 1;funext z;exact (dK1 z).deriv.symm
theorem meas_F3 (N:ℕ)(s m:ℝ):Measurable (F3 (N:=N) s m):=by
  unfold F3 L1 L2 L3 gap;apply (insertion_meas N s m).1.mul;fun_prop
theorem meas_F4 (N:ℕ)(s m:ℝ):Measurable (F4 (N:=N) s m):=by
  unfold F4 L1 L2 L3 L4 gap;apply (insertion_meas N s m).1.mul;fun_prop

private theorem diff_under {N}(f g:ℝ→cartan N→ℝ)(e h:cartan N→ℝ)
    (me:∀t,Measurable (f t))(mg:∀t,Measurable (g t))
    (ie:Integrable e (weylMeasure N))(ih:Integrable h (weylMeasure N))
    (B:∀t∈Icc (-1:ℝ) 1,∀x,‖f t x‖≤e x)(C:∀t∈Icc (-1:ℝ) 1,∀x,‖g t x‖≤h x)
    (D:∀x t,HasDerivAt (fun y↦f y x) (g t x) t) {m:ℝ}(hm:m∈Ioo (-1:ℝ) 1) :
    HasDerivAt (fun z↦∫x,f z x ∂weylMeasure N) (∫x,g m x ∂weylMeasure N) m :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds hm.1 hm.2)
    (Eventually.of_forall (fun z↦(me z).aestronglyMeasurable))
    (ie.mono' (me m).aestronglyMeasurable (Eventually.of_forall (B m (Ioo_subset_Icc_self hm))))
    (mg m).aestronglyMeasurable (Eventually.of_forall (fun x z hz↦C z hz x))
    ih (Eventually.of_forall fun x z _↦D x z)).2

theorem dZ₁ (N:ℕ)(s:ℝ){m:ℝ}(hm:m∈Ioo (-1:ℝ) 1):HasDerivAt (Z1 N s) (Z₂ N s m) m:=
  diff_under (F1 s) (F2 s) (dom s) (dom s) (fun t↦(insertion_meas N s t).2.1)
    (fun t↦(insertion_meas N s t).2.2) (integrable_dom N s) (integrable_dom N s)
    (fun _ h x↦(insertion_envelope s x h).2.1) (fun _ h x↦(insertion_envelope s x h).2.2) (d1 s) hm

theorem dZ₂ (N:ℕ)(s:ℝ){m:ℝ}(hm:m∈Ioo (-1:ℝ) 1):HasDerivAt (Z₂ N s) (Z₃ N s m) m:=
  diff_under (F2 s) (F3 s) (dom s) (major s) (fun t↦(insertion_meas N s t).2.2)
    (meas_F3 N s) (integrable_dom N s) (major_int N s)
    (fun _ h x↦(insertion_envelope s x h).2.2) (fun _ h x↦(moments_bound s x h).1) (dF2 s) hm

theorem dZ₃ (N:ℕ)(s:ℝ){m:ℝ}(hm:m∈Ioo (-1:ℝ) 1):HasDerivAt (Z₃ N s) (Z₄ N s m) m:=
  diff_under (F3 s) (F4 s) (major s) (major s) (meas_F3 N s) (meas_F4 N s)
    (major_int N s) (major_int N s)
    (fun _ h x↦(moments_bound s x h).1) (fun _ h x↦(moments_bound s x h).2) (dF3 s) hm

theorem z₂ (N:ℕ)(s:ℝ):Z₂ N s 0=∫x,insert s x ∂weylMeasure N := by simp [Z₂,F2,F]

theorem z₄ (N:ℕ)(s:ℝ):Z₄ N s 0=∫x,3*(insert s x)^2+L4 s x 0 ∂weylMeasure N := by simp [Z₄,F4,F]

#print axioms dZ₃
end AdS5CFT4.SUSY.SphereFourth
