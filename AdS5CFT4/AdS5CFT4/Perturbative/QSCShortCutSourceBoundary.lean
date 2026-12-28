import AdS5CFT4.Perturbative.QSCShortCutSourceInverse
import AdS5CFT4.Perturbative.QSCShortCutEndpoints

/-! Whole ℓ¹ linear source inverse is holomorphic on the actual physical
slit, with arbitrary two-sided boundary approach to the genuine values.
This concerns linear data only, not iterative nonlinear QSC. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.ShortCut
open Complex Real Set Metric Filter
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem actual_source_holomorphic(g:ℝ)(G:0<g)(c:ℕ→ℂ)(C:Summable (fun k=>‖c k‖)):
    DifferentiableOn ℂ (fun u=>sourceContour g u c) (slit g):=by
  have A:=actual_interior_holomorphic g G
  have D:MapsTo (interior g) (slit g) (ball (0:ℂ) 1):=by
    intro u U
    simpa [Metric.mem_ball,dist_zero_right] using (actual_interior_sheet g G U).2.1
  have H:=A.mul ((source_series_holomorphic c C).comp A D)
  apply H.congr
  intro u U
  exact actual_source_inverse g G U c C

theorem actual_source_limit(g:ℝ)(G:0<g)(c:ℕ→ℂ)(C:Summable (fun k=>‖c k‖))
    {F:Filter ℂ}{a:ℂ}(A:‖a‖≤1)
    (T:Tendsto (interior g) F (𝓝 a))(W:∀ᶠ u in F,u∈slit g):
    Tendsto (fun u=>sourceContour g u c) F (𝓝 (a*sourceSeries c a)):=by
  have H:Tendsto (interior g) F (𝓝[closedBall (0:ℂ) 1] a):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨T,W.mono ?_⟩
    intro u U
    exact (show interior g u∈closedBall (0:ℂ) 1 by
      simpa [Metric.mem_closedBall,dist_zero_right] using (actual_interior_sheet g G U).2.1.le)
  have B:a∈closedBall (0:ℂ) 1:=by simpa [Metric.mem_closedBall,dist_zero_right] using A
  have J:Tendsto (sourceSeries c) (𝓝[closedBall (0:ℂ) 1] a) (𝓝 (sourceSeries c a)):=
    source_series_continuous c C a B
  have S:Tendsto (fun u=>sourceSeries c (interior g u)) F (𝓝 (sourceSeries c a)):=J.comp H
  apply (T.mul S).congr'
  exact W.mono (fun u U=>(actual_source_inverse g G U c C).symm)

theorem actual_source_upper(g x:ℝ)(G:0<g)(X:|x|<2*g)(c:ℕ→ℂ)(C:Summable (fun k=>‖c k‖)):
    Tendsto (fun u=>sourceContour g u c) (𝓝[upperSide] (x:ℂ))
      (𝓝 (conj (upperRoot g x)*sourceSeries c (conj (upperRoot g x)))):=by
  have Z:upperRoot g x≠0:=norm_pos_iff.mp (by rw [upperRoot_norm g x G X];norm_num)
  have T: Tendsto (interior g) (𝓝[upperSide] (x:ℂ)) (𝓝 (conj (upperRoot g x))) :=by
    unfold interior
    rw [←(true_cut_jump g x G X).2]
    exact (actual_upper_limit g x G X).inv₀ Z
  refine actual_source_limit g G c C (by rw [Complex.norm_conj,upperRoot_norm g x G X]) T ?_
  filter_upwards [self_mem_nhdsWithin] with u U
  exact fun H=>(ne_of_gt (show 0<u.im from U)) H.1

theorem actual_source_lower(g x:ℝ)(G:0<g)(X:|x|<2*g)(c:ℕ→ℂ)(C:Summable (fun k=>‖c k‖)):
    Tendsto (fun u=>sourceContour g u c) (𝓝[lowerSide] (x:ℂ))
      (𝓝 (upperRoot g x*sourceSeries c (upperRoot g x))) :=by
  have Z:conj (upperRoot g x)≠0:=norm_pos_iff.mp (by rw [Complex.norm_conj,upperRoot_norm g x G X];norm_num)
  have E:(conj (upperRoot g x))⁻¹=upperRoot g x:=by rw [←(true_cut_jump g x G X).2,inv_inv]
  have T:Tendsto (interior g) (𝓝[lowerSide] (x:ℂ)) (𝓝 (upperRoot g x)):=by
    unfold interior
    rw [←E]
    exact (actual_lower_limit g x G X).inv₀ Z
  refine actual_source_limit g G c C (by rw [upperRoot_norm g x G X]) T ?_
  filter_upwards [self_mem_nhdsWithin] with u U
  exact fun H=>(ne_of_lt (show u.im<0 from U)) H.1

#print axioms actual_source_holomorphic
#print axioms actual_source_upper
#print axioms actual_source_lower
end AdS5CFT4.Perturbative.QSC.ShortCut
