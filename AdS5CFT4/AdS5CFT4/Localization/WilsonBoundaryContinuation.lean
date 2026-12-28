import AdS5CFT4.Localization.WilsonBoundaryContourDeformation
import AdS5CFT4.Localization.WilsonBoundaryPoleEnergy
/-! The source's particular exponentiated boundary dressing factor
has an actual single holomorphic local continuation through the
entire physical unit circle, not merely assigned inside values.
At distant interior points its source continuation, CDD selection,
and full interacting BTBA remain physical input. -/
noncomputable section
open Complex Real Metric Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

theorem source_continuation(g:ℝ):
    ∃r:ℝ,0<r ∧ r<1 ∧
      (∀x:ℂ,r<‖x‖→DifferentiableAt ℂ (fun y=>Complex.exp (Pr g r y)) x) ∧
      ∀x:ℂ,r<‖x‖→‖x‖≠1→F g x=Complex.exp (Pr g r x):=by
  obtain ⟨r,R,T,H⟩:=collar g
  have HS:sphere (0:ℂ) r ⊆ good g:=by
    intro v V
    have N:‖v‖=r:=by simpa [mem_sphere] using V
    exact radial_good R T H N.ge (N.trans_le T.le)
  refine ⟨r,R,T,fun x X=>Complex.differentiableAt_exp.comp x (Pr_holomorphic g r R HS X.ne'),?_⟩
  intro x A B
  rcases lt_or_gt_of_ne B with X|Y
  · rw [interior g X,←deform_inside g r R T H A X,Complex.exp_add]
    congr 1
    unfold logS
    symm
    apply Complex.exp_log
    have V:0<(S g x).re:=(radial_good R T H A.le X.le).2
    intro E
    rw [E,Complex.zero_re] at V
    exact lt_irrefl _ V
  · rw [exterior g Y,deform_outside g r R T H Y]

theorem true_analytic_extension(g:ℝ):
    ∃r:ℝ,0<r ∧ r<1 ∧
      AnalyticOnNhd ℂ (fun y=>Complex.exp (Pr g r y)) {x:ℂ|r<‖x‖} ∧
      ∀x:ℂ,r<‖x‖→‖x‖≠1→F g x=Complex.exp (Pr g r x):=by
  obtain ⟨r,R,T,D,E⟩:=source_continuation g
  have H:IsOpen {x:ℂ|r<‖x‖}:=isOpen_lt continuous_const continuous_norm
  refine ⟨r,R,T,?_,E⟩
  exact (show DifferentiableOn ℂ (fun y=>Complex.exp (Pr g r y)) {x:ℂ|r<‖x‖} from
    fun x X=>(D x X).differentiableWithinAt).analyticOnNhd H

#print axioms true_analytic_extension
end AdS5CFT4.Localization.BoundaryDressing
