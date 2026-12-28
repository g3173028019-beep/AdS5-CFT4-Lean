import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Near-horizon D3 string Regge pole kernel in three
transverse dimensions. Source Shenker–Stanford
arXiv:1412.6087, Eq.(68): the physical complex heat
time is τ−ic and the Yukawa denominator k²+μ² includes
the curvature pole. Keep c fixed and examine transverse
distance x=√τ b. We independently derive the actual
scaled real-momentum integral by Haar dilation; the
worldsheet Regge-pole approximation itself is input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalRegge
open Real Complex Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

abbrev Q3:=EuclideanSpace ℝ (Fin 3)

def scaledDensity (m c z:ℝ)(b q:Q3):ℂ:=
  Complex.exp (-(‖q‖^2:ℝ)+Complex.I*((c*z*‖q‖^2+⟪b,q⟫:ℝ):ℂ))/
    ((m^2+z*‖q‖^2:ℝ):ℂ)

def rawDensity (m c R:ℝ)(b q:Q3):ℂ:=
  Complex.exp (-(R^2*‖q‖^2:ℝ)+Complex.I*((c*‖q‖^2+⟪R•b,q⟫:ℝ):ℂ))/
    ((m^2+‖q‖^2:ℝ):ℂ)

def rawKernel(m c R:ℝ)(b:Q3):ℂ:=∫q,rawDensity m c R b q

theorem density_norm (m c z:ℝ)(b q:Q3)(Z:0≤z):
    ‖scaledDensity m c z b q‖=Real.exp (-‖q‖^2)/(m^2+z*‖q‖^2):=by
  unfold scaledDensity
  rw [norm_div,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  congr 1
  simp [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,←Complex.ofReal_pow]

theorem density_bound {m:ℝ}(M:0 < m)(c z:ℝ)(b q:Q3)(Z:0≤z):
    ‖scaledDensity m c z b q‖≤Real.exp (-‖q‖^2)/m^2:=by
  rw [density_norm _ _ _ _ _ Z]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have W:0≤z*‖q‖^2:=by positivity
  linarith

theorem scaled_change_point {R:ℝ}(P:0 < R)(m c:ℝ)(b q:Q3):
    rawDensity m c R b (R⁻¹•q)=scaledDensity m c ((R⁻¹)^2) b q:=by
  unfold rawDensity scaledDensity
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr P),real_inner_smul_left,real_inner_smul_right]
  have E:R^2*(R⁻¹*‖q‖)^2=‖q‖^2:=by field_simp [P.ne'] <;>ring
  rw [E,show R*(R⁻¹*⟪b,q⟫)=⟪b,q⟫ by field_simp [P.ne']]
  push_cast
  congr 2 <;>ring

theorem exact_scaled_kernel {R:ℝ}(P:0 < R)(m c:ℝ)(b:Q3):
    ((R^3:ℝ):ℂ)*rawKernel m c R b=∫q,scaledDensity m c ((R⁻¹)^2) b q:=by
  have E:=Measure.integral_comp_inv_smul (volume:Measure Q3) (rawDensity m c R b) R
  simp_rw [scaled_change_point P] at E
  rw [show Module.finrank ℝ Q3=3 by simp [Q3],
      abs_of_nonneg (pow_nonneg P.le _),Complex.real_smul] at E
  exact E.symm

theorem gaussian_integrable3:Integrable (fun q:Q3=>Real.exp (-‖q‖^2)) volume:=by
  have H:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b:=(1:ℂ)) (by norm_num) (0:ℂ) (0:Q3)
  apply H.norm.congr
  filter_upwards with q
  simp [Complex.norm_exp,Complex.neg_re,←Complex.ofReal_pow,Complex.ofReal_re]

theorem density_continuous {m:ℝ}(M:0 < m)(c z:ℝ)(Z:0≤z)(b:Q3):
    Continuous (scaledDensity m c z b):=by
  unfold scaledDensity
  have A:Continuous (fun q:Q3=>‖q‖^2):=continuous_norm.pow 2
  have B:Continuous (fun q:Q3=>⟪b,q⟫):=continuous_const.inner continuous_id
  have C:Continuous (fun q:Q3=>((m^2+z*‖q‖^2:ℝ):ℂ)):=
    Complex.continuous_ofReal.comp (continuous_const.add (A.const_mul z))
  have D:Continuous (fun q:Q3=>Complex.exp (-(‖q‖^2:ℝ)+
    Complex.I*((c*z*‖q‖^2+⟪b,q⟫:ℝ):ℂ))):=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp A).neg.add
      ((Complex.continuous_ofReal.comp ((A.const_mul (c*z)).add B)).const_mul Complex.I))
  exact D.div C (fun q=>Complex.ofReal_ne_zero.mpr (by positivity))

theorem actual_scaled_integrable {m:ℝ}(M:0 < m)(c z:ℝ)(Z:0≤z)(b:Q3):
    Integrable (scaledDensity m c z b) volume:=by
  apply (gaussian_integrable3.div_const (m^2)).mono'
    (density_continuous M c z Z b).aestronglyMeasurable
  filter_upwards with q
  exact density_bound M c z b q Z

theorem density_point_limit {m:ℝ}(M:0 < m)(c:ℝ)(b q:Q3):
    Tendsto (fun R:ℝ=>scaledDensity m c ((R⁻¹)^2) b q) atTop
      (𝓝 (scaledDensity m c 0 b q)):=by
  have A:Continuous (fun z:ℝ=>c*z*‖q‖^2+⟪b,q⟫):= by fun_prop
  have B:Continuous (fun z:ℝ=>m^2+z*‖q‖^2):=by fun_prop
  have X:Continuous (fun z:ℝ=>Complex.exp (-(‖q‖^2:ℝ)+
    Complex.I*((c*z*‖q‖^2+⟪b,q⟫:ℝ):ℂ))):=
    Complex.continuous_exp.comp (continuous_const.add ((Complex.continuous_ofReal.comp A).const_mul Complex.I))
  have Y:Continuous (fun z:ℝ=>((m^2+z*‖q‖^2:ℝ):ℂ)):=Complex.continuous_ofReal.comp B
  have Z:((m^2+0*‖q‖^2:ℝ):ℂ)≠0:=by simp [M.ne']
  have C:ContinuousAt (fun z:ℝ=>scaledDensity m c z b q) 0:=X.continuousAt.div Y.continuousAt Z
  exact C.tendsto.comp (by simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)

theorem actual_scaled_limit {m:ℝ}(M:0 < m)(c:ℝ)(b:Q3):
    Tendsto (fun R:ℝ=>((R^3:ℝ):ℂ)*rawKernel m c R b) atTop
      (𝓝 (∫q,scaledDensity m c 0 b q)):=by
  have E:Tendsto (fun R:ℝ=>∫q,scaledDensity m c ((R⁻¹)^2) b q) atTop
      (𝓝 (∫q,scaledDensity m c 0 b q)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun q:Q3=>Real.exp (-‖q‖^2)/m^2)
      (Eventually.of_forall fun R=>(density_continuous M c ((R⁻¹)^2) (sq_nonneg _) b).aestronglyMeasurable)
      ?_ ?_ ?_
    · exact Eventually.of_forall (fun R=>ae_of_all _ fun q=>density_bound M c _ b q (sq_nonneg _))
    · simpa using gaussian_integrable3.div_const (m^2)
    · exact ae_of_all _ (density_point_limit M c b)
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R P
  exact (exact_scaled_kernel P m c b).symm

#print axioms exact_scaled_kernel
#print axioms actual_scaled_limit
end AdS5CFT4.Perturbative.ThermalRegge
