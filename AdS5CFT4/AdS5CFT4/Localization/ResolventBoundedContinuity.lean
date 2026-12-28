import AdS5CFT4.Localization.ResolventBoundedMeasure
import AdS5CFT4.Localization.PlanarGapEnvelope
/-! Actual bounded continuous one-eigenvalue observables converge to
the radius-two semicircle. Use the previously verified global
polynomial envelopes, which control the true unbounded finite-rank
measure outside the limiting compact support. -/
open Real MeasureTheory Finset Filter Polynomial
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Resolvent.Bounded
open JointHermite HermiteKernel

def scaledMean(N:ℕ)(f:ℝ→ℝ):ℝ:=diagMean N (fun x↦f (scale N*x))/(N:ℝ)

theorem diag_poly_int(N:ℕ)(p:ℝ[X]):
    Integrable (fun x:ℝ↦p.eval (scale N*x)*kernel N x x) stdGaussian:=by
  induction p using Polynomial.induction_on' with
  | add p q P Q=>simpa only [eval_add,add_mul,Pi.add_def] using P.add Q
  | monomial d c=>simpa only [eval_monomial,mul_assoc] using (diag_power_integrable N d (scale N)).const_mul c

theorem scaled_poly_limit(p:ℝ[X]):
    Tendsto (fun n:ℕ↦scaledMean (n+2) p.eval) atTop (𝓝 (semicircle p.eval)):=by
  induction p using Polynomial.induction_on' with
  | add p q P Q=>
    have A(N:ℕ):scaledMean N (p+q).eval=scaledMean N p.eval+scaledMean N q.eval:=by
      unfold scaledMean diagMean
      simp_rw [eval_add,add_mul]
      rw [integral_add (diag_poly_int _ _) (diag_poly_int _ _),add_div]
    have B:semicircle (p+q).eval=semicircle p.eval+semicircle q.eval:=by
      unfold semicircle
      simp_rw [eval_add,mul_add]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),mul_add]
    simp_rw [A,B]
    exact P.add Q
  | monomial d c=>
    have A(N:ℕ):scaledMean N (monomial d c).eval=c*diagMoment N d:=by
      unfold scaledMean diagMean diagMoment
      simp_rw [eval_monomial,mul_assoc,integral_const_mul];ring
    have B:semicircle (monomial d c).eval=c*semicircle (fun x↦x^d):=by
      unfold semicircle
      simp_rw [eval_monomial,show ∀x:ℝ,sqrt (4-x^2)*(c*x^d)=c*(sqrt (4-x^2)*x^d) by intro;ring,
        intervalIntegral.integral_const_mul]
      ring
    simp_rw [A,B]
    exact (diagMoment_limit d).const_mul c

theorem scaled_bounded_int(N:ℕ)(f:ℝ→ℝ)(F:Measurable f){C:ℝ}(C0:0≤C)(H:bounded f C):
    Integrable (fun x:ℝ↦f (scale N*x)*kernel N x x) stdGaussian:=
  diag_int N _ (F.comp (measurable_const.mul measurable_id)) C0 (fun x↦H _)

theorem scaled_mono(N:ℕ)(f g:ℝ→ℝ)
    (F:Integrable (fun x:ℝ↦f (scale N*x)*kernel N x x) stdGaussian)
    (G:Integrable (fun x:ℝ↦g (scale N*x)*kernel N x x) stdGaussian)
    (H:∀x,f x≤g x):scaledMean N f≤scaledMean N g:=by
  unfold scaledMean diagMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact integral_mono F G (fun x↦mul_le_mul_of_nonneg_right (H _) (diag_nonnegative _ _))

theorem semicircle_mono(f g:ℝ→ℝ)(F:Continuous f)(G:Continuous g)(H:∀x,f x≤g x):
    semicircle f≤semicircle g:=by
  unfold semicircle
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x _
  exact mul_le_mul_of_nonneg_left (H x) (sqrt_nonneg _)

theorem semicircle_width(p q:ℝ[X]){ε:ℝ}(H:∀x,|x|≤4→q.eval x-p.eval x≤4*ε):
    semicircle q.eval-semicircle p.eval≤4*ε:=by
  unfold semicircle
  rw [←mul_sub,←intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have A:(∫x in (-2:ℝ)..2,sqrt (4-x^2)*q.eval x-sqrt (4-x^2)*p.eval x)≤
      ∫x in (-2:ℝ)..2,(4*ε)*sqrt (4-x^2):=by
    apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x X
    have U:|x|≤4:=by rw [Set.mem_Icc] at X;rw [abs_le];constructor <;> linarith [X.1,X.2]
    rw [←mul_sub,mul_comm (4*ε)]
    exact mul_le_mul_of_nonneg_left (H x U) (sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_left A (by positivity:0≤1/(2*π))).trans_eq
  rw [intervalIntegral.integral_const_mul]
  have M: (1/(2*π))*(∫x in (-2:ℝ)..2,sqrt (4-x^2))=1:=by
    simpa [semicircle] using semicircle_mass
  linarith only [congrArg (fun t:ℝ↦(4*ε)*t) M]

theorem scaled_continuous_limit(f:ℝ→ℝ)(F:Continuous f){C:ℝ}(C0:0≤C)(H:bounded f C):
    Tendsto (fun n:ℕ↦scaledMean (n+2) f) atTop (𝓝 (semicircle f)):=by
  rw [Metric.tendsto_nhds]
  intro ε E
  have HB:∀x,|f x|≤C*(1+x^2):=fun x↦(H x).trans (by nlinarith only [mul_nonneg C0 (sq_nonneg x)])
  obtain ⟨p,q,D,W⟩:=PlanarGap.quadratic_envelope f F C0 HB (by positivity:0<ε/8)
  have L:=semicircle_mono p.eval f p.continuous F (fun z↦(D z).1)
  have R:=semicircle_mono f q.eval F q.continuous (fun z↦(D z).2)
  have U:=semicircle_width p q W
  have P:=Metric.tendsto_nhds.mp (scaled_poly_limit p) (ε/4) (by positivity)
  have Q:=Metric.tendsto_nhds.mp (scaled_poly_limit q) (ε/4) (by positivity)
  filter_upwards [P,Q] with n hp hq
  rw [Real.dist_eq] at hp hq ⊢
  have A:=abs_lt.mp hp
  have B:=abs_lt.mp hq
  have S:=scaled_mono (n+2) p.eval f (diag_poly_int _ p)
    (scaled_bounded_int _ f F.measurable C0 H) (fun z↦(D z).1)
  have T:=scaled_mono (n+2) f q.eval
    (scaled_bounded_int _ f F.measurable C0 H) (diag_poly_int _ q) (fun z↦(D z).2)
  exact abs_lt.2 ⟨by linarith,by linarith⟩

#print axioms scaled_poly_limit
#print axioms scaled_continuous_limit
end AdS5CFT4.Localization.Resolvent.Bounded
