import AdS5CFT4.Localization.SphereBridgeGaussianLaplace
import AdS5CFT4.Localization.CartanCameronMartin
/-! # Actual Cameron--Martin identity for all Hermitian colour increments
The checked one-Cartan density/translation is lifted to the original
outer N² independent colour rows. This is an equality of literal
Lebesgue densities and arbitrary real integrals, not a formal
Gaussian completion of the square or a new source measure.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped ENNReal
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
def colourDen{N m:ℕ}(z:ColourState N m):ℝ:=∏e:Edge N,CartanCameronMartin.den (z e)
theorem den_nonneg{N m:ℕ}(z:ColourState N m):0≤colourDen z:=
  prod_nonneg (fun _ _↦CartanCameronMartin.nn _)
@[fun_prop] theorem den_meas(N m:ℕ):Measurable (colourDen (N:=N) (m:=m)):=by unfold colourDen;fun_prop
theorem cartan_den_i(m:ℕ):Integrable (CartanCameronMartin.den (N:=m)) :=by
  unfold CartanCameronMartin.den
  exact Integrable.fintype_prod (μ:=fun _:Fin m↦(volume:Measure ℝ)) (f:=fun _↦gaussianPDFReal 0 1)
    (fun _↦integrable_gaussianPDFReal 0 1)
theorem colour_full_density(N m:ℕ):
    colourMeasure N m=(volume:Measure (ColourState N m)).withDensity (fun z↦ENNReal.ofReal (colourDen z)):=by
  unfold colourMeasure
  apply Measure.pi_eq
  intro s S
  rw [withDensity_apply _ (MeasurableSet.univ_pi S)]
  change (∫⁻ z,ENNReal.ofReal (colourDen z) ∂(Measure.pi (fun _:Edge N↦(volume:Measure (cartan m)))).restrict (Set.univ.pi s))=_
  rw [Measure.restrict_pi_pi]
  have H:Integrable (colourDen (N:=N) (m:=m)) (Measure.pi (fun i↦(volume:Measure (cartan m)).restrict (s i))):=
    Integrable.fintype_prod (f:=fun _:Edge N↦CartanCameronMartin.den (N:=m))
      (μ:=fun i↦(volume:Measure (cartan m)).restrict (s i)) (fun _↦(cartan_den_i m).restrict)
  rw [←ofReal_integral_eq_lintegral_ofReal H (Eventually.of_forall den_nonneg)]
  unfold colourDen
  rw [integral_fintype_prod_eq_prod (fun _:Edge N↦CartanCameronMartin.den (N:=m)),
      CartanCameronMartin.ofprod _ _ (fun _↦integral_nonneg CartanCameronMartin.nn)]
  apply prod_congr rfl
  intro i _
  rw [CartanCameronMartin.density m,withDensity_apply _ (S i)]
  exact ofReal_integral_eq_lintegral_ofReal (cartan_den_i m).restrict (Eventually.of_forall CartanCameronMartin.nn)
theorem colour_lebesgue{N m:ℕ}(f:ColourState N m→ℝ):
    (∫z,f z ∂colourMeasure N m)=∫z,colourDen z*f z:=by
  rw [colour_full_density,integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ (fun _↦ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (den_nonneg _),smul_eq_mul]
theorem colour_pdf_shift{N m:ℕ}(h z:ColourState N m):
    colourDen z*exp (colourDot h z)=exp (colourSq h/2)*colourDen (z-h):=by
  unfold colourDen colourDot colourSq CartanCameronMartin.den
  simp_rw [sum_div,exp_sum,←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  apply prod_congr rfl
  intro j _
  change gaussianPDFReal 0 1 (z e j)*exp (h e j*z e j)=exp ((h e j)^2/2)*gaussianPDFReal 0 1 (z e j-h e j)
  exact CartanCameronMartin.pdf _ _
theorem colour_translate{N m:ℕ}(h:ColourState N m)(f:ColourState N m→ℝ):
    (∫z,exp (colourDot h z)*f z ∂colourMeasure N m)=
      exp (colourSq h/2)*∫z,f (z+h) ∂colourMeasure N m:=by
  rw [colour_lebesgue,colour_lebesgue,←integral_const_mul]
  have K:=integral_add_right_eq_self (μ:=volume) (fun z:ColourState N m↦exp (colourSq h/2)*(colourDen z*f (z+h))) (-h)
  rw [←K]
  refine integral_congr_ae (Eventually.of_forall (fun z↦?_))
  change colourDen z * (exp (colourDot h z) * f z) = exp (colourSq h / 2) * (colourDen (z + -h) * f (z + -h + h))
  rw [←mul_assoc,colour_pdf_shift,sub_eq_add_neg,show z+-h+h=z by abel];ring
#print axioms colour_full_density
#print axioms colour_translate
end AdS5CFT4.Localization.SphereBridge
