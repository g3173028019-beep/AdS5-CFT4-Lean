import AdS5CFT4.Localization.RankThetaRows
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! # True full-line signed Gaussian row integral and periodic unfolding
The genuine rank-dependent rational kernel is controlled by its proven
linear bound. Absolute Fubini across positive Schwinger time and the
horizontal real coordinate is valid for every nonzero row, and real
integration over one axion period unfolds the actual periodic lattice row.
-/
noncomputable section
open Real MeasureTheory Set Filter Function
open scoped Topology
namespace AdS5CFT4.Localization.RankTheta
open DGWRankLattice IIBR4Lattice

def mix(n:ℕ)(y a x t:ℝ):ℝ:=DGWRankPolynomial.B n t*exp (-(π/y*(x^2+a^2))*t)
theorem positive{y a:ℝ}(Y:0<y)(A:a≠0)(x:ℝ):0<π/y*(x^2+a^2):=by positivity

theorem gaussian_row_bound{n:ℕ}(N:2≤n){y a:ℝ}(Y:0<y)(A:a≠0)(x:ℝ):
    (∫t in Ioi (0:ℝ),‖mix n y a x t‖)≤(coefficientMass n*y^2/(π^2*|a|))*weight |a| x:=by
  let U:=π/y*(x^2+a^2)
  have UP:0<U:=positive Y A x
  have A0:0 < |a|:=abs_pos.mpr A
  have Q:0<x^2+a^2:=by positivity
  have S:|a| ≤ sqrt (x^2+a^2):=(le_sqrt (abs_nonneg _) Q.le).2 (by rw [sq_abs];linarith [sq_nonneg x])
  calc
    _≤∫t in Ioi (0:ℝ),coefficientMass n*(t*exp (-U*t)):=by
      apply integral_mono_ae (rank_integrable N UP).norm ((DGWLattice.gamma_i UP).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (B_linear N T.out.le) (exp_pos _).le).trans_eq (by ring)
    _=coefficientMass n/U^2:=by rw [integral_const_mul,DGWLattice.igamma UP];ring
    _=(coefficientMass n*y^2/π^2)*((1/sqrt (x^2+a^2))*weight |a| x):=by
      unfold U weight
      rw [sq_abs]
      field_simp [pi_ne_zero,Y.ne',Q.ne',(sqrt_pos.2 Q).ne']
      rw [sq_sqrt Q.le]
    _≤_:=by
      have G:1/sqrt (x^2+a^2)≤1/|a|:=div_le_div_of_nonneg_left (by norm_num) A0 S
      have W:0≤weight |a| x:=by unfold weight;positivity
      calc _≤(coefficientMass n*y^2/π^2)*((1/|a|)*weight |a| x):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right G W) (by positivity [mass_nonneg n])
           _=_:=by ring

theorem mix_int{n:ℕ}(N:2≤n){y a:ℝ}(Y:0<y)(A:a≠0):
    Integrable (Function.uncurry (mix n y a)) (volume.prod (volume.restrict (Ioi 0))):=by
  have M:Measurable (Function.uncurry (mix n y a)):=by unfold Function.uncurry mix DGWRankPolynomial.B;fun_prop
  apply (integrable_prod_iff M.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (fun x↦rank_integrable N (positive Y A x)),?_⟩
  apply ((integrable_weight (abs_pos.mpr A)).const_mul (coefficientMass n*y^2/(π^2*|a|))).mono'
    M.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _↦norm_nonneg _))]
  exact gaussian_row_bound N Y A x

theorem w_measurable(n:ℕ)(y a:ℝ):Measurable (w n y a):=by unfold w;fun_prop

theorem w_int{n:ℕ}(N:2≤n){y a:ℝ}(Y:0<y)(A:a≠0):Integrable (w n y a):=by
  apply ((integrable_weight (abs_pos.mpr A)).const_mul (coefficientMass n*y^2/(π^2*|a|))).mono'
    (w_measurable n y a).aestronglyMeasurable
  filter_upwards with x
  unfold w rankCell
  rw [if_neg (positive Y A x).ne',Real.norm_eq_abs]
  exact (abs_integral_le_integral_abs).trans (by simpa only [Real.norm_eq_abs,mix] using gaussian_row_bound N Y A x)

theorem zero_transform{n:ℕ}(N:2≤n){y a:ℝ}(Y:0<y)(A:a≠0):
    (∫x:ℝ,w n y a x)=sqrt y*DGWRankBorelDictionary.V n (π/y*a^2):=by
  have E(x:ℝ):w n y a x=∫t in Ioi (0:ℝ),mix n y a x t:=by
    unfold w rankCell mix
    rw [if_neg (positive Y A x).ne']
  simp_rw [E]
  rw [integral_integral_swap (mix_int N Y A),DGWRankBorelDictionary.V,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  let u:=π*t/y
  have U:0<u:=by unfold u;positivity [T.out]
  have H(x:ℝ):mix n y a x t=
    (DGWRankPolynomial.B n t*exp (-(π/y*a^2)*t))*exp (-u*x^2):=by
    unfold mix
    rw [show -(π/y*(x^2+a^2))*t= -(π/y*a^2)*t+ -u*x^2 by unfold u;field_simp [Y.ne'] <;>ring,exp_add]
    ring
  change (∫x:ℝ,mix n y a x t)=_
  simp_rw [H]
  rw [integral_const_mul,integral_gaussian,show π/u=y/t by unfold u;field_simp [pi_ne_zero,Y.ne',T.out.ne'],sqrt_div Y.le]
  ring

theorem period_i{n:ℕ}(N:2≤n){y a:ℝ}(Y:0<y)(A:a≠0):Integrable (periodize n y a) unit:=by
  have I(d:ℤ):Integrable (fun x:ℝ↦w n y a (x+d)) unit:=((w_int N Y A).comp_add_right (d:ℝ)).integrableOn
  have S:=(w_int N Y A).norm.hasSum_intervalIntegral_comp_add_int.summable
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at S
  let f:=fun d:ℤ↦fun x:ℝ↦w n y a (x+d)
  have J:Integrable (Function.uncurry f) (Measure.count.prod unit):=by
    apply (integrable_prod_iff (stronglyMeasurable_uncurry_of_countable (fun d:ℤ↦
      ((w_measurable n y a).comp (by fun_prop:Measurable (fun x:ℝ↦x+(d:ℝ)))).stronglyMeasurable)).aestronglyMeasurable).2
    refine ⟨Eventually.of_forall I,integrable_count_iff.2 ?_⟩
    exact S.norm
  apply J.integral_prod_right.congr
  filter_upwards [J.prod_left_ae] with x H
  rw [integral_countable H]
  simp [f,Function.uncurry,periodize,Measure.real]

theorem period_unfold{n:ℕ}(N:2≤n){y a:ℝ}(Y:0<y)(A:a≠0):
    (∫x in (0:ℝ)..1,periodize n y a x)=∫x:ℝ,w n y a x:=by
  have I:=w_int N Y A
  have S:=I.norm.hasSum_intervalIntegral_comp_add_int.summable
  have G:=I.hasSum_intervalIntegral_comp_add_int
  simp_rw [intervalIntegral.integral_of_le zero_le_one] at S G
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold periodize
  rw [←integral_tsum_of_summable_integral_norm (fun d:ℤ↦(I.comp_add_right (d:ℝ)).integrableOn) S,G.tsum_eq]

theorem line_unfold{n:ℕ}(N:2≤n){y:ℝ}(Y:0<y){c:ℤ}(C:c≠0):
    (∫x,line n y c x ∂unit)=sqrt y*DGWRankBorelDictionary.V n (π*y*(c:ℝ)^2):=by
  let a:ℝ:=c*y
  have nc:(c:ℝ)≠0:=by exact_mod_cast C
  have A:a≠0:=mul_ne_zero nc Y.ne'
  have I:=period_i N Y A
  have J:IntervalIntegrable (periodize n y a) volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 I
  have R:=(period n y a).intervalIntegral_add_zsmul_eq c 0 ((period n y a).intervalIntegrable₀ one_ne_zero J)
  simp only [zero_add,zsmul_eq_mul,mul_one] at R
  rw [←intervalIntegral.integral_of_le zero_le_one]
  change (∫x in (0:ℝ)..1,periodize n y a ((c:ℝ)*x))=_
  rw [intervalIntegral.integral_comp_mul_left _ nc]
  simp only [mul_zero,mul_one,smul_eq_mul]
  rw [R,period_unfold N Y A,zero_transform N Y A]
  unfold a
  rw [show π/y*((c:ℝ)*y)^2=π*y*(c:ℝ)^2 by field_simp [Y.ne'] <;>ring]
  field_simp [nc]

#print axioms zero_transform
#print axioms line_unfold
end AdS5CFT4.Localization.RankTheta
