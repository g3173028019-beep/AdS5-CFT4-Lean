import AdS5CFT4.Perturbative.FFBubbleProperTime
import AdS5CFT4.Perturbative.InclusiveBPSRates

/-! Positive Euclidean massless bubble with external invariant Q>0,
in dimensional regularization D=4−2e, 0<e<1. Unlike the on-shell
triangle, the Euclidean bubble needs *positive* e for UV convergence.
The radial dimensional Gaussian and Wick rotation are the source
regularization (arXiv:1410.8485 B.2, B.5, B.6). -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInclusive
open Real Set MeasureTheory Filter
open InclusiveBPS (μ betaDensity beta_mass beta_L1)

abbrev ν : Measure ℝ := volume.restrict (Ioi (0:ℝ))
def bubbleDensity (e Q : ℝ) (p : ℝ×ℝ) :=
  p.2^(e-1)*exp (-(Q*p.1*(1-p.1)*p.2))

theorem density_meas (e Q : ℝ) : Measurable (bubbleDensity e Q) := by
  unfold bubbleDensity
  fun_prop

theorem slice_exact {e Q x : ℝ} (he : 0<e) (hQ : 0<Q) (hx : x∈Ioo 0 1) :
    (∫ t,bubbleDensity e Q (x,t) ∂ν)=
      (Gamma e*Q^(-e))*betaDensity (1-e) (1-e) x :=
  MinimalFF.true_bubble_time he hQ hx

theorem true_bubble_L1 {e Q : ℝ} (he : 0<e) (h1 : e<1) (hQ : 0<Q) :
    Integrable (bubbleDensity e Q) (μ.prod ν) := by
  apply (integrable_prod_iff (density_meas e Q).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    apply Integrable.of_integral_ne_zero
    rw [slice_exact he hQ hx]
    have X : 0<x := hx.1
    have H : 0<1-x := sub_pos.mpr hx.2
    have G := Gamma_pos_of_pos he
    unfold betaDensity
    exact (show 0<(Gamma e*Q^(-e))*(x^(1-e-1)*(1-x)^(1-e-1)) by positivity).ne'
  · apply Integrable.congr ((beta_L1 (sub_pos.mpr h1) (sub_pos.mpr h1)).const_mul (Gamma e*Q^(-e)))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [←slice_exact he hQ hx]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have T : 0<t := ht
    have H : 0≤bubbleDensity e Q (x,t) :=
      mul_nonneg (Real.rpow_nonneg T.le _) (exp_pos _).le
    rw [Real.norm_of_nonneg H]

def bubble (e Q : ℝ) := ∫ p,bubbleDensity e Q p ∂(μ.prod ν)

theorem true_bubble_exact {e Q : ℝ} (he : 0<e) (h1 : e<1) (hQ : 0<Q) :
    bubble e Q = Gamma e*Q^(-e)*Gamma (1-e)^2/Gamma (2-2*e) := by
  unfold bubble
  rw [integral_prod _ (true_bubble_L1 he h1 hQ)]
  exact MinimalFF.actual_bubble_exact he h1 hQ

/-- The same MS-bar Gamma normalization as the virtual triangle, with
the opposite sign of the Euclidean convergence regulator. -/
theorem normalized_euclidean_bubble {e Q M : ℝ} (he : 0<e) (h1 : e<1/2)
    (hQ : 0<Q) (hM : 0<M) :
    exp (eulerMascheroniConstant*e)*M^e*bubble e Q =
      InclusiveBPS.virtNorm (-e)*exp (-e*log (Q/M))/(e*(1-2*e)) := by
  rw [true_bubble_exact he (by linarith) hQ]
  unfold InclusiveBPS.virtNorm
  rw [show 2-2*e=1-2*e+1 by ring,Gamma_add_one (by linarith : 1-2*e≠0),show Gamma e=Gamma (e+1)/e by rw [Gamma_add_one he.ne']; field_simp]
  rw [log_div hQ.ne' hM.ne',show -e*(log Q-log M)=log Q*(-e)+log M*e by ring,
    exp_add,←Real.rpow_def_of_pos hQ,←Real.rpow_def_of_pos hM]
  rw [show 1- -e=e+1 by ring,show 1+ -e=1-e by ring,show 1+2* -e=1-2*e by ring,
    show -eulerMascheroniConstant* -e=eulerMascheroniConstant*e by ring]
  field_simp [he.ne', (show 1-2*e≠0 by linarith), (Gamma_pos_of_pos (show 0<1-2*e by linarith)).ne']
  <;> ring

#print axioms true_bubble_L1
#print axioms true_bubble_exact
#print axioms normalized_euclidean_bubble
end AdS5CFT4.Perturbative.KonishiInclusive
