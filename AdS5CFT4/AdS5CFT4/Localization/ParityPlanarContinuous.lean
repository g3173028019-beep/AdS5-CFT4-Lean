import AdS5CFT4.Localization.ParityMomentLimit
import AdS5CFT4.Localization.SelectedSpectralMass
import AdS5CFT4.Localization.ResolventBoundedContinuity
/-! From the genuinely derived parity-sea moments to the actual
bounded continuous one-color law. Uses the existing global
polynomial semicircle envelopes, with positive selected diagonal
measure. This is a fixed-test weak limit of the unbounded Gaussian
Cartan model, not a compact-eigenvalue assumption. -/
open MeasureTheory ProbabilityTheory Polynomial Finset Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open JointHermite OrientifoldWilson
def parityMean(N e:ℕ)(f:ℝ→ℝ):ℝ:=
  (∫x:ℝ,f (scale2 N*x)*SelectedJoint.kernel (chosen e N) x x ∂stdGaussian)/(N:ℝ)
lemma parity_poly_int(N e:ℕ)(p:ℝ[X]):
    Integrable (fun x:ℝ↦p.eval (scale2 N*x)*SelectedJoint.kernel (chosen e N) x x) stdGaussian:=by
  simp_rw [SelectedJoint.kernel,term_diag,mul_sum]
  apply integrable_finsetSum
  intro i _
  have H:=integrable_gaussianPoly (p.comp (C (scale2 N)*X)*hermiteR (chosen e N i)*hermiteR (chosen e N i)) 0
  apply (H.div_const ((chosen e N i).factorial:ℝ)).congr
  exact Filter.Eventually.of_forall (fun x↦by
    simp [orb_read,eval_comp,eval_mul]
    ring)
lemma parity_poly_limit(e:ℕ)(E:e≤1)(p:ℝ[X]):
    Tendsto (fun n:ℕ↦parityMean (n+2) e p.eval) atTop (𝓝 (semicircle p.eval)):=by
  induction p using Polynomial.induction_on' with
  | add p q P Q=>
    have A(N:ℕ):parityMean N e (p+q).eval=parityMean N e p.eval+parityMean N e q.eval:=by
      unfold parityMean
      simp_rw [eval_add,add_mul]
      rw [integral_add (parity_poly_int N e p) (parity_poly_int N e q),add_div]
    have B:semicircle (p+q).eval=semicircle p.eval+semicircle q.eval:=by
      unfold semicircle
      simp_rw [eval_add,mul_add]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),mul_add]
    simp_rw [A,B]
    exact P.add Q
  | monomial d c=>
    have A(N:ℕ):parityMean N e (monomial d c).eval=c*parityMoment N e d:=by
      unfold parityMean
      simp_rw [eval_monomial,mul_assoc,integral_const_mul]
      rw [mul_div_assoc,parity_measure]
    have B:semicircle (monomial d c).eval=c*semicircle (fun x↦x^d):=by
      unfold semicircle
      simp_rw [eval_monomial,show ∀x:ℝ,sqrt (4-x^2)*(c*x^d)=c*(sqrt (4-x^2)*x^d) by intro;ring,
        intervalIntegral.integral_const_mul]
      ring
    simp_rw [A,B]
    exact (parity_moment_limit e d E).const_mul c
lemma parity_bounded_int(N e:ℕ)(f:ℝ→ℝ)(M:Measurable f){C:ℝ}(C0:0≤C)(H:∀x,|f x|≤C):
    Integrable (fun x:ℝ↦f (scale2 N*x)*SelectedJoint.kernel (chosen e N) x x) stdGaussian:=by
  apply ((kernel_diag_integrable (chosen e N)).const_mul C).mono'
    ((M.comp (by fun_prop)).mul (kernel_diag_meas _)).aestronglyMeasurable
  filter_upwards with x
  change ‖f (scale2 N*x)*SelectedJoint.kernel (chosen e N) x x‖≤C*SelectedJoint.kernel (chosen e N) x x
  simp only [norm_eq_abs,abs_mul,abs_of_nonneg (kernel_diag_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (H _) (kernel_diag_nonneg _ _)
lemma parity_mono(N e:ℕ)(f g:ℝ→ℝ)
    (F:Integrable (fun x:ℝ↦f (scale2 N*x)*SelectedJoint.kernel (chosen e N) x x) stdGaussian)
    (G:Integrable (fun x:ℝ↦g (scale2 N*x)*SelectedJoint.kernel (chosen e N) x x) stdGaussian)
    (H:∀x,f x≤g x):parityMean N e f≤parityMean N e g:=by
  unfold parityMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact integral_mono F G (fun x↦mul_le_mul_of_nonneg_right (H _) (kernel_diag_nonneg _ _))
theorem parity_continuous_limit(e:ℕ)(E:e≤1)(f:ℝ→ℝ)(F:Continuous f){C:ℝ}(C0:0≤C)(H:∀x,|f x|≤C):
    Tendsto (fun n:ℕ↦parityMean (n+2) e f) atTop (𝓝 (semicircle f)):=by
  rw [Metric.tendsto_nhds]
  intro ε Eε
  have HB:∀x,|f x|≤C*(1+x^2):=fun x↦(H x).trans (by nlinarith only [mul_nonneg C0 (sq_nonneg x)])
  obtain ⟨p,q,D,W⟩:=PlanarGap.quadratic_envelope f F C0 HB (by positivity:0<ε/8)
  have L:=Resolvent.Bounded.semicircle_mono p.eval f p.continuous F (fun z↦(D z).1)
  have R:=Resolvent.Bounded.semicircle_mono f q.eval F q.continuous (fun z↦(D z).2)
  have U:=Resolvent.Bounded.semicircle_width p q W
  have P:=Metric.tendsto_nhds.mp (parity_poly_limit e E p) (ε/4) (by positivity)
  have Q:=Metric.tendsto_nhds.mp (parity_poly_limit e E q) (ε/4) (by positivity)
  filter_upwards [P,Q] with n hp hq
  rw [Real.dist_eq] at hp hq ⊢
  have A:=abs_lt.mp hp
  have B:=abs_lt.mp hq
  have S:=parity_mono (n+2) e p.eval f (parity_poly_int _ _ _) (parity_bounded_int _ _ f F.measurable C0 H) (fun z↦(D z).1)
  have T:=parity_mono (n+2) e f q.eval (parity_bounded_int _ _ f F.measurable C0 H) (parity_poly_int _ _ _) (fun z↦(D z).2)
  exact abs_lt.2 ⟨by linarith,by linarith⟩
#print axioms parity_continuous_limit
end AdS5CFT4.Localization.SelectedJoint
