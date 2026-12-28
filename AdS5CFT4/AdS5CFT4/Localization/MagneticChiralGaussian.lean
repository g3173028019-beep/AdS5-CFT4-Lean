import AdS5CFT4.Localization.CartanCameronMartin
/-! Actual Cameron–Martin tilt for complex-valued pole correlation
functions. In addition to equality of Bochner integrals, establish
integrability of the original tilted function from integrability in
the translated Gaussian, using its literal density and volume
translation. -/
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped BigOperators ENNReal
noncomputable section
namespace AdS5CFT4.Localization.MagneticChiral
open CartanCameronMartin

lemma gaussian_lebesgue{N:ℕ}(f:cartan N→ℂ):
    (∫x,f x ∂gaussianCartan N)=∫x,den x • f x:=by
  rw [density,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _↦ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (nn _)]
lemma gaussian_integrable_iff{N:ℕ}(f:cartan N→ℂ):
    Integrable f (gaussianCartan N)↔Integrable (fun x↦den x • f x) volume:=by
  rw [density,integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ (fun _↦ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (nn _)]
lemma tilt_den{N:ℕ}(h x:cartan N):
    den x*exp (∑i,h i*x i)=exp (∑i,h i^2/2)*den (x-h):=by
  unfold den
  rw [exp_sum,exp_sum,←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl (fun i _↦pdf (x i) (h i))
theorem translate_complex{N:ℕ}(h:cartan N)(f:cartan N→ℂ):
    (∫x,exp (∑i,h i*x i) • f x ∂gaussianCartan N)=
      exp (∑i,h i^2/2) • ∫x,f (x+h) ∂gaussianCartan N:=by
  rw [gaussian_lebesgue,gaussian_lebesgue,←integral_smul]
  have K:=integral_add_right_eq_self (μ:=volume)
    (fun x:cartan N↦exp (∑i,h i^2/2) • (den x • f (x+h))) (-h)
  rw [←K]
  apply integral_congr_ae
  filter_upwards with x
  rw [show x+-h+h=x by abel]
  simp only [smul_smul,←sub_eq_add_neg]
  rw [tilt_den]
theorem tilt_integrable{N:ℕ}(h:cartan N)(f:cartan N→ℂ)
    (F:Integrable (fun x↦f (x+h)) (gaussianCartan N)):
    Integrable (fun x↦exp (∑i,h i*x i) • f x) (gaussianCartan N):=by
  rw [gaussian_integrable_iff] at F ⊢
  have P:=measurePreserving_add_right (volume:Measure (cartan N)) (-h)
  have I:Integrable (fun x:cartan N↦den x • f (x+h))
      (Measure.map (fun x:cartan N↦x+(-h)) volume):=by rw [P.map_eq];exact F
  have J:=I.comp_measurable (f:=fun x:cartan N↦x+(-h)) (by fun_prop)
  apply (J.smul (exp (∑i,h i^2/2))).congr
  filter_upwards with x
  change exp (∑i,h i^2/2) • (den (x+-h) • f (x+-h+h))=
    den x • (exp (∑i,h i*x i) • f x)
  rw [show x+-h+h=x by abel]
  simp only [smul_smul,←sub_eq_add_neg]
  rw [tilt_den]
#print axioms translate_complex
#print axioms tilt_integrable
end AdS5CFT4.Localization.MagneticChiral
