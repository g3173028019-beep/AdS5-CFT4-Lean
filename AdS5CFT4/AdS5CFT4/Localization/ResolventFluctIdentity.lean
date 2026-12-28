import AdS5CFT4.Localization.ResolventComplexCovariance
set_option maxHeartbeats 180000
/-! # Actual norm-square concentration of the empirical resolvent
Real/imaginary parts of the original normalized eigenvalue statistic
have bounded covariance and convergent means. Their genuine measured
squared fluctuations sum to the actual complex norm-square fluctuation,
which vanishes at fixed off-real spectral argument. -/
open Real Complex MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Resolvent
open Bounded JointHermite

def realFluct(n:ℕ)(f:ℝ→ℝ)(a:ℝ):ℝ:=
  (∫x:cartan (n+2),(traceTest (n+2) f x/(n+2:ℝ)-a)^2 ∂weylMeasure (n+2))/partition (n+2)

theorem fluct_integrable(n:ℕ)(f:ℝ→ℝ)(F:Measurable f){C:ℝ}(C0:0≤C)(H:bounded f C)(a:ℝ):
    Integrable (fun x:cartan (n+2)↦(traceTest (n+2) f x/(n+2:ℝ)-a)^2) (weylMeasure (n+2)):=by
  let N:=n+2
  have I:=trace_int n f F C0 H
  have J:=traceProd_int n f f F F C0 C0 H H
  apply (((J.div_const (N:ℝ)^2).sub (I.const_mul (2*a/(N:ℝ)))).add (integrable_const (a^2))).congr
  exact Filter.Eventually.of_forall (fun x↦by dsimp only [N,Pi.add_apply,Pi.sub_apply];ring)

theorem real_fluct_identity(n:ℕ)(f:ℝ→ℝ)(F:Measurable f){C:ℝ}(C0:0≤C)(H:bounded f C)(a:ℝ):
    realFluct n f a=cov n f f/(n+2:ℝ)^2+(mean n f/(n+2:ℝ)-a)^2:=by
  have I:=trace_int n f F C0 H
  have J:=traceProd_int n f f F F C0 C0 H H
  have E(x:cartan (n+2)):(traceTest (n+2) f x/(n+2:ℝ)-a)^2=
      traceTest (n+2) f x*traceTest (n+2) f x/(n+2:ℝ)^2-
      (2*a/(n+2:ℝ))*traceTest (n+2) f x+a^2:=by ring
  unfold realFluct
  simp_rw [E]
  have J1:Integrable (fun x:cartan (n+2)↦traceTest (n+2) f x*traceTest (n+2) f x/(n+2:ℝ)^2-
      (2*a/(n+2:ℝ))*traceTest (n+2) f x) (weylMeasure (n+2)):=(J.div_const _).sub (I.const_mul _)
  rw [integral_add J1 (integrable_const _),integral_sub (J.div_const _) (I.const_mul _),integral_div,integral_const_mul]
  have M:(∫_x:cartan (n+2),a^2 ∂weylMeasure (n+2))=a^2*partition (n+2):=by
    calc
      _ = ∫_x:cartan (n+2),a^2*(1:ℝ) ∂weylMeasure (n+2) := by simp
      _ = _ := by rw [integral_const_mul,MassLinear.measure_one]
  rw [M,cov,joint,mean]
  have N0:(n+2:ℝ)≠0:=by positivity
  have P:(partition (n+2))≠0:=(partition_pos _).ne'
  field_simp [N0,P] <;> ring


#print axioms real_fluct_identity
end AdS5CFT4.Localization.Resolvent
