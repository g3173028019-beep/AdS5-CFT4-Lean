import AdS5CFT4.Localization.MassLocalPolynomial
/-! # Actual local readout is a finite-color polynomial linear functional
The massive Weyl integration is linear on every polynomial on the
physical small mass interval. This supports genuine moving linear
combinations of traces, including sphere lower-charge subtractions.
-/
noncomputable section
open MeasureTheory Real Finset Set MvPolynomial
namespace AdS5CFT4.Localization.MassLocal
open MassHessian MassEnvelope MassWilson

theorem polynomial_mass_int{N:ℕ}(p:Poly N)(s:ℝ){m:ℝ}(H:m∈Icc (-1:ℝ) 1):
    Integrable (fun x:cartan N↦eval x p*F s m x) (weylMeasure N):=by
  let A:=polynomial p
  apply (dom_integrable (major A) s).mono' ((eval_measurable p).mul (insertion_meas N s m).1).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x↦(signed_envelope A s x H).1)

theorem moment_read{N:ℕ}(p:Poly N)(s m:ℝ):
    localMoment p s m=(∫x:cartan N,eval x p*F s m x ∂weylMeasure N)/Z N s m:=rfl

theorem moment_add{N:ℕ}(p q:Poly N)(s:ℝ){m:ℝ}(H:m∈Icc (-1:ℝ) 1):
    localMoment (p+q) s m=localMoment p s m+localMoment q s m:=by
  simp only [moment_read,map_add,add_mul]
  rw [integral_add (polynomial_mass_int p s H) (polynomial_mass_int q s H),add_div]

theorem moment_smul{N:ℕ}(a:ℝ)(p:Poly N)(s m:ℝ):
    localMoment (a • p) s m=a*localMoment p s m:=by
  simp only [moment_read,MvPolynomial.smul_eq_C_mul,map_mul,eval_C,mul_assoc,integral_const_mul]
  ring

def readout{N:ℕ}(s m:ℝ)(H:m∈Icc (-1:ℝ) 1):Poly N→ₗ[ℝ]ℝ where
  toFun:=fun p↦localMoment p s m
  map_add':=fun p q↦moment_add p q s H
  map_smul':=fun a p↦moment_smul a p s m

@[simp] theorem readout_apply{N:ℕ}(s m:ℝ)(H:m∈Icc (-1:ℝ) 1)(p:Poly N):
    readout s m H p=localMoment p s m:=rfl

theorem readout_bilinear{N:ℕ}(s m:ℝ)(H:m∈Icc (-1:ℝ) 1):
    ∀p q r:Poly N,∀a:ℝ,
      readout s m H (p*(q+a•r))=readout s m H (p*q)+a*readout s m H (p*r):=by
  intro p q r a
  rw [mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]

#print axioms polynomial_mass_int
#print axioms readout_bilinear
end AdS5CFT4.Localization.MassLocal
