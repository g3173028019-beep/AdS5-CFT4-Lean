import AdS5CFT4.Gauge.TensorHorizonAnalyticResidual
import AdS5CFT4.Gauge.TensorHorizonFormalDimension
/-! Independence of the actual convergent horizon modes, not just
of their formal symbols. A power series vanishing on a neighborhood
has every original coefficient zero, by the checked termwise
derivative formula on shrinking disks. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries Filter Set
open scoped PowerSeries Topology
theorem seriesValue_at_zero (Y:ℂ⟦X⟧):seriesValue Y 0=coeff 0 Y:=by
  unfold seriesValue
  rw [tsum_eq_single 0]
  · simp
  · intro m hm;rw [zero_pow hm,mul_zero]
theorem derivative_value_vanish {Y:ℂ⟦X⟧} {D S:ℝ} (p:0<D) (s:1≤S) (B:CoeffBound Y D S)
    (H:seriesValue Y =ᶠ[𝓝 0] (fun _=>0)):
    seriesValue (derivative Y) =ᶠ[𝓝 0] (fun _=>0):=by
  obtain ⟨ε,ep,E⟩:=Metric.eventually_nhds_iff_ball.mp H
  have sp:0<S:=by linarith
  let r:ℝ:=min ε (1/(4*S))
  have rp:0<r:=lt_min ep (by positivity)
  apply Metric.eventually_nhds_iff_ball.mpr
  refine ⟨r,rp,?_⟩
  intro z hz
  have hz1:‖z‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have h1:‖z‖<1/(4*S):=lt_of_lt_of_le hz1 (min_le_right _ _)
  have h2:z∈Metric.ball (0:ℂ) ε:=by simpa only [Metric.mem_ball,dist_zero_right] using lt_of_lt_of_le hz1 (min_le_left _ _)
  have Z:=series_hasDeriv p s B h1
  have W:HasDerivAt (seriesValue Y) 0 z:=by
    apply (hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds h2] with u hu
    exact E u hu
  exact Z.unique W
theorem vanishing_coeff {Y:ℂ⟦X⟧} {D S:ℝ} (p:0<D) (s:1≤S) (B:CoeffBound Y D S)
    (H:seriesValue Y =ᶠ[𝓝 0] (fun _=>0)) (m:ℕ):coeff m Y=0:=by
  induction m generalizing Y D S with
  | zero=>simpa only [seriesValue_at_zero] using H.eq_of_nhds
  | succ m IH=>
    have V:=IH (D:=D*S) (S:=2*S) (Y:=derivative Y) (by positivity) (by linarith)
      (derivative_bound p s B) (derivative_value_vanish p s B H)
    rw [coeff_derivative] at V
    have nz:((m:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero m
    exact (mul_eq_zero.mp V).resolve_right nz
theorem actual_value_injective {n:ℕ} (κ:ℂ) {Y:ℂ⟦X⟧} (E:residual (horizonQ n) κ Y=0)
    (H:seriesValue Y =ᶠ[𝓝 0] (fun _=>0)):Y=0:=by
  obtain ⟨D,S,p,s,B⟩:=series_exponential κ Y E
  ext m;rw [map_zero];exact vanishing_coeff p s B H m
theorem evaluated_sum_near {n:ℕ} (κ c d:ℂ) {F G:ℂ⟦X⟧}
    (A:residual (horizonQ n) κ F=0) (B:residual (horizonQ n) κ G=0):
    seriesValue (C c*F+C d*G) =ᶠ[𝓝 0] (fun z=>c*seriesValue F z+d*seriesValue G z):=by
  obtain ⟨D,S,p,s,H⟩:=series_exponential κ F A
  obtain ⟨D',S',p',s',H'⟩:=series_exponential κ G B
  have ps:0<S:=by linarith
  have ps':0<S':=by linarith
  apply Metric.eventually_nhds_iff_ball.mpr
  refine ⟨min (1/S) (1/S'),lt_min (by positivity) (by positivity),?_⟩
  intro z hz
  have z0:‖z‖<min (1/S) (1/S'):=by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have h1:S*‖z‖<1:=by
    have V:‖z‖*S<1:=(lt_div_iff₀ ps).mp (lt_of_lt_of_le z0 (min_le_left _ _))
    linarith
  have h2:S'*‖z‖<1:=by
    have V:‖z‖*S'<1:=(lt_div_iff₀ ps').mp (lt_of_lt_of_le z0 (min_le_right _ _))
    linarith
  exact (sv_add (sv_C c (show SumValue z F (seriesValue F z) from ⟨value_summable p s H h1,rfl⟩))
    (sv_C d (show SumValue z G (seriesValue G z) from ⟨value_summable p' s' H' h2,rfl⟩))).2
theorem local_analytic_mode_independence {n:ℕ} (p:0<n) (κ:ℂ) (root:(hMatrix n κ).det=0):
    ∃F G:ℂ⟦X⟧,residual (horizonQ n) κ F=0 ∧ residual (horizonQ n) κ G=0 ∧
      (∀c d:ℂ,(fun z=>c*seriesValue F z+d*seriesValue G z)=ᶠ[𝓝 0] (fun _=>0)→c=0∧d=0):=by
  obtain ⟨F,G,A,B,L,_⟩:=formal_root_spans p κ root
  refine ⟨F,G,A,B,?_⟩
  intro c d C0
  apply L c d
  exact actual_value_injective κ (solution_C_add n κ c d A B) ((evaluated_sum_near κ c d A B).trans C0)
#print axioms actual_value_injective
#print axioms local_analytic_mode_independence
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

