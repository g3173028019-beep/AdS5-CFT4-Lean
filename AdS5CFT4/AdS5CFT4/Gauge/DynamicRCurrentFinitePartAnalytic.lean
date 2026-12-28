import AdS5CFT4.Gauge.RNVectorDrude
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Analyticity of the ACTUAL thermally regular Maxwell finite UV
part near the origin, after its logarithmic counterterm. Old
uniform integrable domination of the radial remainder is reused;
pointwise complex analytic dependence follows from a bounded
evaluation of the closed-interval resolvent. Cauchy's genuine
derivative estimate gives a parameter-uniform integrable bound
before differentiating this actual finite-part integral. -/
noncomputable section
namespace AdS5CFT4.Gauge.DynamicRCurrent
open Complex Filter Set MeasureTheory Metric
open AdS5CFT4.Gauge.RNVector.Hot
open BulkSound (S extn ext_cont)
open ShearVolterra (Seg clip)
open scoped Topology ContDiff

def remAt(p:Params)(t:ℝ):S→L[ℂ] ℂ:=
  ((t:ℂ)⁻¹)•(((uMap p (clip t))^2:ℂ)•ContinuousMap.evalCLM ℂ (clip t)-
     ContinuousMap.evalCLM ℂ (clip 0))
theorem remAt_apply(p:Params)(t:ℝ)(W:S):
    remAt p t W=(extn (uMap p^2*W) t-extn W 0)/(t:ℂ):=by
  unfold remAt extn
  simp [ContinuousMap.mul_apply,ContinuousMap.pow_apply,div_eq_mul_inv]
  ring
theorem rem_repr(p:Params)(l:ℂ)(t:ℝ):rem p l t=remAt p t (slope p l):=by
  rw [remAt_apply]
  rfl

def remD(p:Params)(l:ℂ)(t:ℝ):ℂ:=remAt p t (deriv (slope p) l)

theorem rem_jet(p:Params){l:ℂ}(hg:good p l)(t:ℝ):
    HasDerivAt (fun z=>rem p z t) (remD p l t) l:=by
  simp_rw [rem_repr]
  exact (remAt p t).hasFDerivAt.comp_hasDerivAt l
    ((analytic_slope p hg).differentiableAt (by simp)).hasDerivAt

theorem meas_rem(p:Params)(l:ℂ):Measurable (rem p l):=by
  unfold rem
  exact ((ext_cont _).measurable.sub measurable_const).div continuous_ofReal.measurable
theorem meas_remD(p:Params)(l:ℂ):Measurable (remD p l):=by
  unfold remD
  simp_rw [remAt_apply]
  exact ((ext_cont _).measurable.sub measurable_const).div continuous_ofReal.measurable

theorem small_disk(p:Params):∃δ:ℝ,0<δ ∧ ∀ l:ℂ,‖l‖<3*δ→
    good p l ∧ ‖l‖≤1 ∧ ‖slope p l‖≤1 ∧ source p l≠0:=by
  obtain ⟨r,rp,hr⟩:=Metric.mem_nhds_iff.mp (small p)
  refine ⟨r/3,by positivity,?_⟩
  intro l hl
  apply hr
  rw [Metric.mem_ball,dist_zero_right]
  linarith

theorem uniform_rem_derivative(p:Params){δ:ℝ}(hd:0<δ)
    (smallP:∀ l:ℂ,‖l‖<3*δ→good p l ∧ ‖l‖≤1 ∧ ‖slope p l‖≤1 ∧ source p l≠0)
    {l:ℂ}(hl:‖l‖<δ){t:ℝ}(ht:t∈Ioc 0 1):
    ‖remD p l t‖≤major p t/δ:=by
  have cb:∀ z∈closedBall l δ,‖z‖<3*δ:=by
    intro z hz
    have H:‖z-l‖≤δ:=by simpa [mem_closedBall,dist_eq_norm] using hz
    have J:‖z‖≤‖z-l‖+‖l‖:=by simpa [sub_add_cancel] using norm_add_le (z-l) l
    linarith
  have gd (z:ℂ)(hz:z∈closedBall l δ):DifferentiableAt ℂ (fun v=>rem p v t) z:=
    (rem_jet p (smallP z (cb z hz)).1 t).differentiableAt
  have C:DiffContOnCl ℂ (fun v=>rem p v t) (ball l δ):=by
    constructor
    · intro z hz;exact (gd z (ball_subset_closedBall hz)).differentiableWithinAt
    · intro z hz
      exact (gd z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt
  have B:∀z∈sphere l δ,‖rem p z t‖≤major p t:=by
    intro z hz
    have k:=smallP z (cb z (sphere_subset_closedBall hz))
    exact rem_bound p k.1 k.2.1 k.2.2.1 ht
  have J:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd C B
  rwa [(rem_jet p (smallP l (by linarith)).1 t).deriv] at J

theorem finiteZ_analytic(p:Params):AnalyticAt ℂ (fun l=>finiteZ p l 0) 0:=by
  obtain ⟨δ,hd,smallP⟩:=small_disk p
  apply DifferentiableOn.analyticAt (s:=ball (0:ℂ) δ) _ (ball_mem_nhds _ hd)
  intro l hl
  have hln:‖l‖<δ:=by simpa [mem_ball,dist_zero_right] using hl
  have hm:ball (0:ℂ) δ∈𝓝 l:=isOpen_ball.mem_nhds hl
  let μ:=MeasureTheory.volume.restrict (Ioc (0:ℝ) 1)
  have k:=smallP l (by linarith)
  have int:Integrable (rem p l) μ:=(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (remainder_int p k.1 k.2.1 k.2.2.1)
  have boundi:Integrable (fun t=>major p t/δ) μ:=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (major_int p)).div_const δ
  have B(z:ℂ)(hz:z∈ball (0:ℂ) δ):‖z‖<3*δ:=by
    have H:‖z‖<δ:=by simpa [mem_ball,dist_zero_right] using hz
    linarith
  have J:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=fun l t=>rem p l t)
    (F':=remD p) (bound:=fun t=>major p t/δ) hm
    (.of_forall fun l=>(meas_rem p l).aestronglyMeasurable) int
    (meas_remD p l).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht z hz=>
      uniform_rem_derivative p hd smallP (by simpa [mem_ball,dist_zero_right] using hz) ht) boundi
    (.of_forall fun t z hz=>rem_jet p (smallP z (B z hz)).1 t)
  have D:=J.2.const_add ((U p 1:ℂ)^2)
  unfold finiteZ
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact D.differentiableAt.differentiableWithinAt

#print axioms rem_jet
#print axioms uniform_rem_derivative
#print axioms finiteZ_analytic
end AdS5CFT4.Gauge.DynamicRCurrent
