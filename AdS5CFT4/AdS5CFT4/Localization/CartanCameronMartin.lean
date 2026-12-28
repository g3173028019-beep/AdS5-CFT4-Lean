import AdS5CFT4.Localization.MagneticMehta
/-! # Genuine finite-dimensional Cartan Cameron–Martin formula
The original magnetic calculation has a real θ-dependent linear source
before the imaginary shift of the two pole determinants. This file moves
that source under the entire integral, not only at fixed eigenvalues. -/
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal
noncomputable section
namespace AdS5CFT4.Localization.CartanCameronMartin

def den {N : ℕ} (x : cartan N) := ∏i,gaussianPDFReal 0 1 (x i)
theorem nn {N : ℕ} (x : cartan N) : 0≤den x := prod_nonneg (fun _ _ ↦gaussianPDFReal_nonneg ..)
@[fun_prop] theorem meas (N : ℕ) : Measurable (den (N:=N)) := by unfold den;fun_prop
theorem ofprod {ι : Type*} (s : Finset ι) (f : ι→ℝ) (h : ∀i,0≤f i) :
    ENNReal.ofReal (∏i∈s,f i)=∏i∈s,ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s ni ih => rw [prod_insert ni,prod_insert ni,ENNReal.ofReal_mul (h i),ih]

theorem density (N : ℕ) :
    gaussianCartan N=(volume:Measure (cartan N)).withDensity (fun x ↦ENNReal.ofReal (den x)) := by
  apply Measure.pi_eq;intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x,ENNReal.ofReal (den x) ∂(Measure.pi (fun _ : Fin N ↦(volume:Measure ℝ))).restrict (Set.univ.pi s))=_
  rw [Measure.restrict_pi_pi]
  have I : Integrable (den (N:=N)) (Measure.pi (fun i ↦(volume:Measure ℝ).restrict (s i))) :=
    Integrable.fintype_prod (f:=fun _ : Fin N ↦gaussianPDFReal 0 1) (fun i ↦(integrable_gaussianPDFReal _ _).restrict)
  rw [←ofReal_integral_eq_lintegral_ofReal I (Eventually.of_forall nn)]
  unfold den;rw [integral_fin_nat_prod_eq_prod,ofprod _ _ (fun i ↦integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  apply prod_congr rfl;intro i _;exact (gaussianReal_apply_eq_integral 0 (by norm_num : (1:NNReal)≠0) (s i)).symm

theorem lebesgue {N : ℕ} (f : cartan N→ℝ) :
    (∫x,f x ∂gaussianCartan N)=∫x,den x*f x := by
  rw [density,integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ (fun _ ↦ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (nn _),smul_eq_mul]

theorem pdf (x h : ℝ) :
    gaussianPDFReal 0 1 x*exp (h*x)=exp (h^2/2)*gaussianPDFReal 0 1 (x-h) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_assoc,←exp_add,mul_left_comm,←exp_add];congr 2;ring

theorem translate {N : ℕ} (h : cartan N) (f : cartan N→ℝ) :
    (∫x,exp (∑i,h i*x i)*f x ∂gaussianCartan N)=
      exp (∑i,h i^2/2)*∫x,f (x+h) ∂gaussianCartan N := by
  rw [lebesgue,lebesgue,←integral_const_mul]
  have P (x : cartan N) : den x*exp (∑i,h i*x i)=exp (∑i,h i^2/2)*den (x-h) := by
    unfold den;rw [exp_sum,exp_sum,←prod_mul_distrib,←prod_mul_distrib]
    exact prod_congr rfl (fun i _ ↦pdf (x i) (h i))
  have K := integral_add_right_eq_self (μ:=volume) (fun x : cartan N ↦exp (∑i,h i^2/2)*(den x*f (x+h))) (-h)
  rw [←K];apply integral_congr_ae;filter_upwards with x
  rw [←mul_assoc,P,sub_eq_add_neg,show x+-h+h=x by abel];ring

#print axioms density
#print axioms translate
end AdS5CFT4.Localization.CartanCameronMartin
