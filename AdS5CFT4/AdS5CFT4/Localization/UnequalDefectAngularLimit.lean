import AdS5CFT4.Localization.UnequalDefectAngularOrthogonal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Taking the radial origin limit only after the actual Legendre
projection. A uniform bound on the whole compact angular interval
controls the moving propagator; no angular moment is assigned by an
OPE ansatz. -/
noncomputable section
open Real Polynomial Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect

def radialIntegrand (s:ℕ)(r x:ℝ):ℝ:=x^s*(1-x)^s/(angularD r x)^(s+1)

lemma radial_integrand_cont {r:ℝ}(R:0≤r)(H:r<1)(s:ℕ):
    ContinuousOn (radialIntegrand s r) (Icc 0 1):=by
  have A:Continuous (fun x:ℝ ↦x^s*(1-x)^s):=
    (continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)
  have D:Continuous (angularD r):=continuous_const.sub (continuous_id.const_mul _)
  have B:ContinuousOn (fun x:ℝ ↦angularD r x^(s+1)) (Icc 0 1):=(D.pow (s+1)).continuousOn
  exact A.continuousOn.div B (fun x X=>pow_ne_zero _ (angularD_pos R H X.2).ne')

lemma radial_angular_bound(s:ℕ){r x:ℝ}(R:0≤r)(B:r≤1/2)(X:x∈Icc (0:ℝ) 1):
    ‖radialIntegrand s r x‖≤(4:ℝ)^(s+1):=by
  have P:0<angularD r x:=angularD_pos R (by linarith) X.2
  have D:1/4≤angularD r x:=by
    have H:0≤(1-r-1/2)*(1-r+1/2):=mul_nonneg (by linarith) (by linarith)
    nlinarith [angularD_lower R X.2]
  have Q:0≤x^s*(1-x)^s:=mul_nonneg (pow_nonneg X.1 _) (pow_nonneg (by linarith [X.2]) _)
  have Q': x^s*(1-x)^s≤1:=
    (mul_le_mul (pow_le_one₀ X.1 X.2) (pow_le_one₀ (by linarith [X.2]) (by linarith [X.1]))
      (pow_nonneg (by linarith [X.2]) _) zero_le_one).trans_eq (one_mul 1)
  unfold radialIntegrand
  rw [Real.norm_of_nonneg (div_nonneg Q (pow_nonneg P.le _))]
  have F:=pow_le_pow_left₀ (by norm_num: (0:ℝ)≤1/4) D (s+1)
  refine (div_le_div_of_nonneg_right Q' (pow_nonneg P.le _)).trans ?_
  have J:=one_div_le_one_div_of_le (by positivity : (0:ℝ)<(1/4)^(s+1)) F
  convert J using 1
  rw [one_div,←inv_pow]
  norm_num

theorem radial_angular_limit (s:ℕ):
    Tendsto (radialAngular s) (𝓝[>] (0:ℝ)) (𝓝 (angularMass s)) := by
  unfold radialAngular angularMass
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound:=fun _=> (4:ℝ)^(s+1))
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r R
    apply ContinuousOn.aestronglyMeasurable
    · apply (radial_integrand_cont R.1.le R.2 s).mono
      rw [uIoc_of_le zero_le_one];exact Ioc_subset_Icc_self
    · exact measurableSet_uIoc
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1/2)] with r R
    apply Eventually.of_forall
    intro x X
    rw [uIoc_of_le zero_le_one] at X
    exact radial_angular_bound s R.1.le R.2.le ⟨X.1.le,X.2⟩
  · exact intervalIntegrable_const
  · apply Eventually.of_forall
    intro x X
    have C:Continuous (fun r:ℝ=>angularD r x):=
      ((continuous_const.add continuous_id).pow 2).sub (continuous_id.const_mul 4 |>.mul_const x)
    have Z:angularD 0 x=1:=by norm_num [angularD]
    have D:ContinuousAt (fun r:ℝ=>angularD r x^(s+1)) 0:=(C.pow _).continuousAt
    have V:ContinuousAt (radialIntegrand s · x) 0:=
      continuousAt_const.div D (by change angularD 0 x^(s+1)≠0;rw [Z,one_pow];norm_num)
    simpa only [radialIntegrand,Z,one_pow,div_one] using V.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem spin_kernel_limit(s:ℕ):
  Tendsto (fun r:ℝ ↦spinProject s (fun x↦(angularD r x)⁻¹)/r^s)
    (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have M:(angularMass s)≠0:=(angularMass_pos s).ne'
  have L:=(radial_angular_limit s).div_const (angularMass s)
  rw [div_self M] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r R
  unfold spinProject
  simp_rw [←div_eq_mul_inv]
  change radialAngular s r/angularMass s=angularPole s r/((4:ℝ)^s*angularMass s)/r^s
  rw [angular_pole_exact R.1.le R.2,mul_pow]
  field_simp [M,pow_ne_zero s R.1.ne']

#print axioms radial_angular_limit
#print axioms spin_kernel_limit
end AdS5CFT4.Localization.UnequalDefect
