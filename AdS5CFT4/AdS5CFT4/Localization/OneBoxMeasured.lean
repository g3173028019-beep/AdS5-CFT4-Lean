import AdS5CFT4.Localization.OneBoxIntegral
import AdS5CFT4.Localization.MassLinear
import AdS5CFT4.Localization.InverseGapRegularAE
import AdS5CFT4.Localization.WilsonMultiplicative
import Mathlib.MeasureTheory.Integral.Prod
/-! # Original one-instanton Hessian under the finite-rank Weyl measure
The singular-looking colour expression is integrated only on its true
regular full-measure locus. The real kernel is globally L¹ in the
Cartan and residue variables; Fubini and the real Hermite Andréief
identity give a one-dimensional integral of a genuine finite matrix
determinant, at arbitrary positive rescaling of the Gaussian Cartan. -/
noncomputable section
open MeasureTheory Filter Finset Complex
namespace AdS5CFT4.Localization.OneBox

local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero:(1:ℝ)≠0)).1
  apply Integrable.of_integral_ne_zero
  rw [MassLinear.measure_one]
  exact (partition_pos N).ne'

def scaled{N:ℕ}(s:ℝ)(a:cartan N):Fin N→ℝ:=fun i↦s*a i

theorem scaled_injective{N:ℕ}(a:cartan N)(s:ℝ)(S:s≠0)(A:Function.Injective a):
    Function.Injective (scaled s a):=by
  intro i j E
  exact A (mul_left_cancel₀ S E)

theorem weyl_regular{N:ℕ}:∀ᵐa:cartan N ∂weylMeasure N,Function.Injective a:=
  (withDensity_absolutelyContinuous _ _).ae_le (InverseGap.regular_ae N)

def jointKernel(N:ℕ)(s:ℝ)(p:cartan N×ℝ):ℝ:=positiveKernel (scaled s p.1) p.2

theorem joint_cont(N:ℕ)(s:ℝ):Continuous (jointKernel N s):=by
  unfold jointKernel positiveKernel
  exact continuous_const.sub (continuous_finsetProd univ (fun (i:Fin N) _↦
    profile_continuous.comp (show Continuous (fun p:cartan N×ℝ↦p.2-s*p.1 i) by fun_prop)))

theorem joint_integrable(N:ℕ)(s:ℝ):
    Integrable (jointKernel N s) ((weylMeasure N).prod volume):=by
  have C:Continuous (jointKernel N s):=joint_cont N s
  rw [integrable_prod_iff C.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun a↦kernel_integrable (scaled s a)),?_⟩
  apply (integrable_const (μ:=weylMeasure N) ((N:ℝ)*Real.pi)).mono'
      C.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards with a
  have E:(∫u:ℝ,‖jointKernel N s (a,u)‖)=(∫u:ℝ,positiveKernel (scaled s a) u):=by
    apply integral_congr_ae
    filter_upwards with u
    exact abs_of_nonneg (kernel_nonneg (scaled s a) u)
  rw [E,Real.norm_eq_abs,abs_of_nonneg (kernel_mass_bound (scaled s a)).1]
  exact (kernel_mass_bound (scaled s a)).2

def test(s u z:ℝ):ℝ:=profile (u-s*z)

theorem test_admissible(N:ℕ)(s u:ℝ):WilsonMultiplicative.Admissible N (test s u):=by
  intro i j
  have H:Integrable (fun z:ℝ↦WilsonMultiplicative.hfun i z*WilsonMultiplicative.hfun j z) stdGaussian:=by
    simpa [WilsonMultiplicative.hfun,Polynomial.eval_mul,gaussianPoly] using
      integrable_gaussianPoly (hermiteR i*hermiteR j) 0
  have C:Continuous (test s u):=profile_continuous.comp (by fun_prop)
  have M:Continuous (fun z:ℝ↦WilsonMultiplicative.hfun i z*WilsonMultiplicative.hfun j z*test s u z):=by
    unfold WilsonMultiplicative.hfun
    exact ((hermiteR i).continuous.mul (hermiteR j).continuous).mul C
  apply H.norm.mono' M.aestronglyMeasurable
  filter_upwards with z
  rw [norm_mul,Real.norm_eq_abs (test s u z)]
  unfold test
  rw [abs_of_nonneg (profile_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (profile_le_one _)

theorem determinant_complement(N:ℕ)(s u:ℝ):
    (∫a:cartan N,positiveKernel (scaled s a) u ∂weylMeasure N)/partition N=
         1-(WilsonMultiplicative.compressed N (test s u)).det:=by
  have H:Integrable (fun a:cartan N↦∏i:Fin N,test s u (a i)) (weylMeasure N):=by
    have C:Continuous (fun a:cartan N↦∏i:Fin N,test s u (a i)):=continuous_finsetProd univ
      (fun i _↦profile_continuous.comp (show Continuous (fun a:cartan N↦u-s*a i) by fun_prop))
    apply (integrable_const (μ:=weylMeasure N) (1:ℝ)).mono' C.aestronglyMeasurable
    filter_upwards with a
    rw [Real.norm_eq_abs]
    unfold test
    rw [abs_of_nonneg (prod_nonneg (fun i _↦profile_nonneg _))]
    exact prod_le_one₀ (fun i _↦profile_nonneg _) (fun i _↦profile_le_one _)
  change (∫a:cartan N,1-∏i:Fin N,test s u (a i) ∂weylMeasure N)/partition N=_
  rw [integral_sub (integrable_const _) H,MassLinear.measure_one,sub_div,div_self (partition_pos N).ne']
  congr 1
  rw [←WilsonMultiplicative.observable_det (test_admissible N s u)]
  unfold WilsonMultiplicative.observable
  rw [integral_weylMeasure]

def measuredOneBox(N:ℕ)(s:ℝ):ℝ:=
  (∫a:cartan N,deriv (deriv (fun m:ℝ↦(EllipsoidInstantonSectors.coefficient
        (scaled s a) 1 1 (shifted m) 1).re)) 0 ∂weylMeasure N)/partition N

theorem actual_gaussian_one_box(N:ℕ)(s:ℝ)(S:s≠0):
    measuredOneBox N s=-(2/Real.pi)*(∫u:ℝ,1-(WilsonMultiplicative.compressed N (test s u)).det):=by
  unfold measuredOneBox
  have E:(∫a:cartan N,deriv (deriv (fun m:ℝ↦(EllipsoidInstantonSectors.coefficient
        (scaled s a) 1 1 (shifted m) 1).re)) 0 ∂weylMeasure N)=
      ∫a:cartan N,regularHessian (scaled s a) ∂weylMeasure N:=by
    apply integral_congr_ae
    filter_upwards [weyl_regular (N:=N)] with a A
    exact true_hessian_integral _ (scaled_injective a s S A)
  rw [E]
  unfold regularHessian
  rw [integral_const_mul, mul_div_assoc]
  congr 1
  have H:=integral_integral_swap (f:=fun a:cartan N↦fun u:ℝ↦positiveKernel (scaled s a) u)
    (joint_integrable N s)
  rw [H,←integral_div]
  simp_rw [determinant_complement]

#print axioms joint_integrable
#print axioms actual_gaussian_one_box
end AdS5CFT4.Localization.OneBox
