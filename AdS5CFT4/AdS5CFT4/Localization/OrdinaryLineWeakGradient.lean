import AdS5CFT4.Localization.OrdinaryLineLogDerivative
/-! The actual conformally weighted free scalar two-point
metric and the independent weak beta/anomalous-dimension
readout for generic ζ circular Wilson coupling. BGT
1712.06874 Eq.(1.4),(1.6),(1.8),(1.12),(3.12–15).
The beta coefficient and two-loop finite observable from
the original interacting Feynman calculation are physical
inputs; the free-theory integrated metric and dimension
response are computed independently in position space. -/
noncomputable section
open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.OrdinaryWeak

def freeNorm(lam:ℝ):ℝ:=lam/(8*π^2)
def metricCut(lam a:ℝ):ℝ:=4*π*(∫y in a..π-a,(1-cos (2*y))*freeNorm lam/(4*sin y^2))

theorem actual_weighted_metric(lam:ℝ){a:ℝ}(A:0<a)(B:a<π/2):
    metricCut lam a=lam/(4*π)*(π-2*a):=by
  unfold metricCut
  have E:(∫y in a..π-a,(1-cos (2*y))*freeNorm lam/(4*sin y^2))=
      ∫y in a..π-a,freeNorm lam/2:=by
    apply integral_congr
    intro y Y
    rw [uIcc_of_le (by linarith)] at Y
    have H:sin y≠0:=sin_nonzero (lt_of_lt_of_le A Y.1) (by linarith [Y.2])
    dsimp only
    rw [cos_two_mul']
    rw [show 1-(cos y^2-sin y^2)=2*sin y^2 by nlinarith [sin_sq_add_cos_sq y]]
    field_simp [H] <;>ring
  rw [E,intervalIntegral.integral_const]
  unfold freeNorm
  simp only [smul_eq_mul]
  field_simp [pi_ne_zero]
  <;>ring

theorem metric_limit(lam:ℝ):Tendsto (metricCut lam) (𝓝[>]0) (𝓝 (lam/4)):=by
  have H:ContinuousAt (fun a:ℝ=>lam/(4*π)*(π-2*a)) 0:=by fun_prop
  have T:=H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have E:Tendsto (fun a:ℝ=>lam/(4*π)*(π-2*a)) (𝓝[>]0) (𝓝 (lam/4)):=by
    convert T using 1
    congr 1;field_simp [pi_ne_zero];ring
  apply E.congr'
  have C:∀ᶠ a in 𝓝 (0:ℝ),a∈Iio (π/2):=Iio_mem_nhds (show (0:ℝ)<π/2 by linarith [pi_pos])
  filter_upwards [self_mem_nhdsWithin,C.filter_mono nhdsWithin_le_nhds] with a A B
  exact (actual_weighted_metric lam A B).symm

def beta(lam z:ℝ):ℝ:=lam/(8*π^2)*z*(z^2-1)
def weakFreeDifference(lam z:ℝ):ℝ:=lam^2/(128*π^2)*(1-z^2)^2
def anomalous(lam z:ℝ):ℝ:=lam/(8*π^2)*(3*z^2-1)

theorem beta_deriv(lam z:ℝ):HasDerivAt (beta lam) (anomalous lam z) z:=by
  unfold beta anomalous
  convert (((hasDerivAt_id' z).const_mul (lam/(8*π^2))).mul (((hasDerivAt_id' z).pow 2).sub_const 1)) using 1 <;>
    first | rfl | simp only [Pi.pow_apply];ring
theorem free_gradient(lam z:ℝ):HasDerivAt (weakFreeDifference lam) (lam/4*beta lam z) z:=by
  unfold weakFreeDifference beta
  convert (((hasDerivAt_id' z).pow 2).const_sub 1).pow 2 |>.const_mul (lam^2/(128*π^2)) using 1 <;>
    first | rfl | simp only [Pi.pow_apply];field_simp [pi_ne_zero] <;>ring

theorem free_hessian(lam z:ℝ):
    deriv (deriv (weakFreeDifference lam)) z=lam/4*anomalous lam z:=by
  rw [show deriv (weakFreeDifference lam)=fun x=>lam/4*beta lam x from funext (fun x=>(free_gradient lam x).deriv)]
  exact ((beta_deriv lam z).const_mul (lam/4)).deriv

/-- The measured integrated dimension insertion reproduces the
source's finite weak Hessian coefficient when its independently
specified beta-derived anomalous dimension is inserted. -/
theorem integrated_hessian(lam z:ℝ):
    Tendsto (fun a=>freeNorm lam*anomalous lam z*
      (deriv (dimIntegral a) 0-logCounterterm a)) (𝓝[>]0)
      (𝓝 (deriv (deriv (weakFreeDifference lam)) z)):=by
  rw [free_hessian]
  have H:=true_dimension_response.const_mul (freeNorm lam*anomalous lam z)
  convert H using 1
  unfold freeNorm
  field_simp [pi_ne_zero]
  <;>ring

theorem actual_fixed_points{lam:ℝ}(L:0<lam):
    beta lam 0=0 ∧ beta lam 1=0 ∧ anomalous lam 0= -lam/(8*π^2) ∧
      anomalous lam 1=lam/(4*π^2) ∧ weakFreeDifference lam 1<weakFreeDifference lam 0:=by
  unfold beta anomalous weakFreeDifference
  have P:π≠0:=pi_ne_zero
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · field_simp [P];ring
  · norm_num
    positivity

#print axioms actual_weighted_metric
#print axioms metric_limit
#print axioms integrated_hessian
#print axioms actual_fixed_points
end AdS5CFT4.Localization.OrdinaryWeak
