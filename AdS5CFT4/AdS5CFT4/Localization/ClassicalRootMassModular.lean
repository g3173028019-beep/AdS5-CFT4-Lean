import AdS5CFT4.Localization.ClassicalRootMassHessian
import AdS5CFT4.Localization.ClassicalRootMassWeak
import AdS5CFT4.Localization.MassModular
/-! # Actual zero-instanton coupling Laplacian for all B/C/D
We differentiate the true log-partition mass Hessian in y=Im τ
after its mass derivatives have been justified. The group-dependent
scale c is explicit; no independent interchange with a weak series
or with the nonperturbative sum is presumed. -/
open MeasureTheory Filter Real Finset Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassCoupling MassModular MassLinear MassKernel

theorem response_sources (N k:ℕ)(K:k≤2):response N k=W N k (source (μ N k)):=by
  funext s
  unfold response insert W source
  rw [integral_finsetSum _ (fun r _↦(i0 (μ N k) _ (measRoot k r) (integrable2 k K r) s).const_mul 2)]
  simp only [integral_const_mul,←mul_sum]
theorem source_first(N k:ℕ)(K:k≤2)(s:ℝ):
    HasDerivAt (W N k (source (μ N k))) (W N k (source1 (μ N k)) s) s:=by
  unfold W
  exact ((HasDerivAt.fun_sum (u:=roots N k) (fun r _↦source_d (μ N k)
    (fun x↦rootVal k x r) (measRoot k r) (integrable2 k K r) s)).const_mul 2).div_const _
theorem source_second(N k:ℕ)(K:k≤2)(s:ℝ):
    HasDerivAt (W N k (source1 (μ N k))) (W N k (source2 (μ N k)) s) s:=by
  unfold W
  exact ((HasDerivAt.fun_sum (u:=roots N k) (fun r _↦source1_d (μ N k)
    (fun x↦rootVal k x r) (measRoot k r) (integrable2 k K r) s)).const_mul 2).div_const _
theorem measured_coupling(N k:ℕ)(K:k≤2)(s:ℝ):
    (s^2*W N k (source2 (μ N k)) s+3*s*W N k (source1 (μ N k)) s)/16=G N k s:=by
  unfold G W
  simp_rw [←measured (μ N k) _ (measRoot k _) (integrable2 k K _) (s:=s)]
  simp only [←sum_div,sum_add_distrib,←mul_sum]
  ring
theorem operator(N k:ℕ)(K:k≤2)(c:ℝ){y:ℝ}(hy:0<y):
    y^2/4*deriv (deriv (fun u↦deriv (deriv (fun m↦log (Z N k (c*rho u) m))) 0)) y=
      G N k (c*rho y):=by
  let f:ℝ→ℝ:=fun t↦W N k (source (μ N k)) (c*t)
  let f1:ℝ→ℝ:=fun t↦c*W N k (source1 (μ N k)) (c*t)
  let f2:ℝ→ℝ:=fun t↦c^2*W N k (source2 (μ N k)) (c*t)
  have A(t:ℝ):HasDerivAt f (f1 t) t:=by
    apply ((source_first N k K (c*t)).comp t ((hasDerivAt_id' t).const_mul c)).congr_deriv
    unfold f1;ring
  have B(t:ℝ):HasDerivAt f1 (f2 t) t:=by
    apply (((source_second N k K (c*t)).comp t ((hasDerivAt_id' t).const_mul c)).const_mul c).congr_deriv
    unfold f2;ring
  simp only [log_mass_hessian N k K,response_sources N k K]
  change y^2/4*deriv (deriv (fun u↦f (rho u))) y=_
  rw [radial f f1 f2 A B hy,←measured_coupling N k K (c*rho y)]
  unfold f1 f2
  ring
#print axioms operator
end AdS5CFT4.Localization.ClassicalRootMass
