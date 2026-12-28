import AdS5CFT4.Perturbative.CoulombForwardBoxBound

/-! Restored actual physical imaginary boundary value from the original
complex integrand via dominated convergence. The positive-regulator
complex integral is absolutely integrable, including both endpoints. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombForward
open Real Complex Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def forward(M s e:ℝ):ℂ:=∫x,row M s e x ∂μ
def cutValue(M s x:ℝ):ℝ:=if M-s*x*(1-x)<0 then Real.pi/(s*x)^2 else 0

theorem row_meas(M s e:ℝ)(E:0<e)(S:0<s):AEStronglyMeasurable (row M s e) μ:=by
  let f:ℝ→ℂ:=fun x=>-(1-x:ℝ)/((s*x:ℝ):ℂ)/massA M e-
      (Complex.log (D M e (s*x) (1-x))-Complex.log (massA M e))/((s*x:ℝ):ℂ)^2
  have H:Measurable f:=by unfold f D massA;fun_prop
  refine H.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
  exact (exact_row M s e x E S X.1).symm

theorem regL1(M s e:ℝ)(E:0<e)(S:0<s):Integrable (row M s e) μ:=by
  apply (integrable_const (μ:=μ) (1/e^2)).mono' (row_meas M s e E S)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
  exact whole_row_bound M s e x E X

theorem actual_boundary_limit(M s:ℝ)(P:0<M)(S:0<s)
    (N:∀ᵐ x ∂μ,M-s*x*(1-x)≠0):
    Tendsto (fun e:ℝ=>(forward M s e).im) rightZero
      (𝓝 (∫x,cutValue M s x ∂μ)):=by
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun e x=>(row M s e x).im) (f:=cutValue M s)
    (fun _=>cap M s)
    (by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
      exact Complex.continuous_im.comp_aestronglyMeasurable (row_meas M s e E S))
    (by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
      simpa [Real.norm_eq_abs] using uniform_im_bound M s e x P S E X)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,N] with x X Q
      exact physical_row_limit M s x P S X.1 Q)
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e E
  exact integral_im (regL1 M s e E S)

theorem below_threshold(M s:ℝ)(P:0<M)(S:0<s)(U:s<4*M):
    Tendsto (fun e:ℝ=>(forward M s e).im) rightZero (𝓝 0):=by
  have H:∀ x:ℝ,0<M-s*x*(1-x):=by
    intro x
    have K:=mul_nonneg S.le (sq_nonneg (x-1/2))
    nlinarith
  have T:=actual_boundary_limit M s P S (Eventually.of_forall (fun x=>(H x).ne'))
  have J:cutValue M s=0:=by
    funext x
    simp [cutValue,(H x).not_gt]
  rw [J] at T
  simpa using T

#print axioms regL1
#print axioms actual_boundary_limit
#print axioms below_threshold
end AdS5CFT4.Perturbative.CoulombForward
