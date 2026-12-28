import AdS5CFT4.Localization.SphereBridgeTwoDensity
import AdS5CFT4.Localization.SphereBridgeHermitian
/-! # Actual non-Abelian two-matrix Gaussian density
The independent scalar sheared Gaussian laws are the literal
normalized densities on each real two-variable coordinate.
Their genuine finite product density is then proved on
Lebesgue product volume; the original matrix traces reconstruct
its exponent, including every off-diagonal Hermitian coordinate.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
abbrev Plane:=ℝ×ℝ
abbrev planeVolume:Measure Plane:=(volume:Measure ℝ).prod (volume:Measure ℝ)
def oneLaw(a b c s:ℝ):Measure Plane:=
    ((gaussianReal 0 (v1 a b c s)).prod (gaussianReal 0 (w2 b c s))).map (shear (condSlope b c))
def realDensity(a b c s:ℝ)(x:Plane):ℝ:=
    gaussianPDFReal 0 (v1 a b c s) x.1*gaussianPDFReal (condSlope b c*x.1) (w2 b c s) x.2
theorem real_density_nonneg(a b c s:ℝ)(x:Plane):0≤realDensity a b c s x:=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
@[fun_prop] theorem real_density_meas(a b c s:ℝ):Measurable (realDensity a b c s):=by
  unfold realDensity gaussianPDFReal
  fun_prop
theorem one_law_probability(a b c s:ℝ):IsProbabilityMeasure (oneLaw a b c s):=
    (Measure.isProbabilityMeasure_map_iff (shear_meas _).aemeasurable).mpr inferInstance
theorem one_law_density{a b c s:ℝ}(A:0<a)(B:0<b)(C:0<c)(S:0<s):
    oneLaw a b c s=planeVolume.withDensity (fun p↦ENNReal.ofReal (realDensity a b c s p)):=by
  have U:0<firstVariance a b c s:=first_pos A B C S
  have V:0<residualVariance b c s:=residual_pos B C S
  have J:v1 a b c s≠0:=by unfold v1;positivity
  have K:w2 b c s≠0:=by unfold w2;positivity
  unfold oneLaw
  rw [actual_shear_density J K]
  congr 1;funext p
  unfold shearDensity realDensity gaussianPDF
  rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
theorem scalar_density_integrable{a b c s:ℝ}(A:0<a)(B:0<b)(C:0<c)(S:0<s):
    Integrable (realDensity a b c s) planeVolume:=by
  letI:=one_law_probability a b c s
  have H:∫⁻p,ENNReal.ofReal (realDensity a b c s p) ∂planeVolume=1:=by
    rw [←MeasureTheory.setLIntegral_univ,←withDensity_apply _ MeasurableSet.univ,
      ←one_law_density A B C S,measure_univ]
  have J:=integrable_toReal_of_lintegral_ne_top (μ:=planeVolume)
    (ENNReal.measurable_ofReal.comp (real_density_meas a b c s)).aemeasurable (show (∫⁻p,ENNReal.ofReal (realDensity a b c s p) ∂planeVolume)≠⊤ by rw [H];norm_num)
  refine J.congr (Filter.Eventually.of_forall (fun x↦?_))
  exact ENNReal.toReal_ofReal (real_density_nonneg a b c s x)
theorem ofReal_prod{ι:Type*}(s:Finset ι)(f:ι→ℝ)(F:∀i,0≤f i):
    ENNReal.ofReal (∏i∈s,f i)=∏i∈s,ENNReal.ofReal (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s I ih=>rw [prod_insert I,prod_insert I,ENNReal.ofReal_mul (F i),ih]
def fullDensity{ι:Type*}[Fintype ι](a b c s:ℝ)(p:ι→Plane):ℝ:=
    ∏i,realDensity a b c s (p i)
theorem full_density_nonneg{ι:Type*}[Fintype ι](a b c s:ℝ)(p:ι→Plane):
    0≤fullDensity a b c s p:=prod_nonneg (fun _ _↦real_density_nonneg ..)
theorem actual_product_density{ι:Type*}[Fintype ι]{a b c s:ℝ}(A:0<a)(B:0<b)(C:0<c)(S:0<s):
    Measure.pi (fun _:ι↦oneLaw a b c s)=
      (Measure.pi (fun _:ι↦planeVolume)).withDensity (fun p↦ENNReal.ofReal (fullDensity a b c s p)):=by
  letI : ∀i:ι,IsProbabilityMeasure (oneLaw a b c s):=fun _↦one_law_probability a b c s
  apply Measure.pi_eq
  intro t T
  rw [withDensity_apply _ (MeasurableSet.univ_pi T)]
  change (∫⁻p,ENNReal.ofReal (fullDensity a b c s p)
    ∂(Measure.pi (fun _:ι↦planeVolume)).restrict (Set.univ.pi t))=_
  rw [Measure.restrict_pi_pi]
  have J:Integrable (fullDensity (ι:=ι) a b c s) (Measure.pi (fun i↦planeVolume.restrict (t i))):=
    Integrable.fintype_prod (f:=fun _:ι↦realDensity a b c s)
      (fun i↦(scalar_density_integrable A B C S).restrict)
  rw [←ofReal_integral_eq_lintegral_ofReal J (Filter.Eventually.of_forall (full_density_nonneg a b c s))]
  unfold fullDensity
  rw [integral_fintype_prod_eq_prod,ofReal_prod _ _ (fun _↦integral_nonneg (fun x↦real_density_nonneg a b c s x))]
  apply prod_congr rfl
  intro i _
  rw [one_law_density A B C S,withDensity_apply _ (T i)]
  rw [ofReal_integral_eq_lintegral_ofReal (scalar_density_integrable A B C S).restrict
    (Filter.Eventually.of_forall (real_density_nonneg a b c s))]
def matrixPairAction{N:ℕ}(a b c s:ℝ)(X Y:MatN N):ℂ:=
    (Matrix.trace (X*X)/(a:ℂ)+Matrix.trace ((Y-X)*(Y-X))/(b:ℂ)+Matrix.trace (Y*Y)/(c:ℂ))/(2*(s:ℂ))
theorem actual_pair_matrix_action{N:ℕ}(a b c s:ℝ)(p:Edge N→Plane):
    matrixPairAction a b c s (material (fun e↦(p e).1)) (material (fun e↦(p e).2))=
      (∑e:Edge N,pairAction a b c s (p e):ℝ):=by
  unfold matrixPairAction pairAction
  rw [←material_sub,actual_trace_square,actual_trace_square,actual_trace_square]
  try simp only [Pi.sub_apply]
  push_cast
  simp only [sum_div]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_div]
theorem original_matrix_exponent{N:ℕ}{a b c s:ℝ}(A:0<a)(B:0<b)(C:0<c)(S:0<s)(p:Edge N→Plane):
    fullDensity a b c s p=
      (sqrt (2*π*firstVariance a b c s)*sqrt (2*π*residualVariance b c s))⁻¹^(N^2)*
        exp (-(matrixPairAction a b c s (material (fun e↦(p e).1))
          (material (fun e↦(p e).2))).re):=by
  unfold fullDensity realDensity
  simp_rw [actual_original_density A B C S,prod_mul_distrib,prod_const,card_univ,Fintype.card_prod,
    Fintype.card_fin,←Real.exp_sum]
  rw [actual_pair_matrix_action,Complex.ofReal_re,pow_two,sum_neg_distrib]
#print axioms actual_product_density
#print axioms actual_pair_matrix_action
#print axioms original_matrix_exponent
end AdS5CFT4.Localization.SphereBridge
