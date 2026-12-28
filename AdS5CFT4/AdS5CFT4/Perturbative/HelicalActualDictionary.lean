import AdS5CFT4.Perturbative.HelicalProjectedLimit
/-! # Explicit connection to the restored actual classical circular transport.
The strong class function is the trace of the actual Dyson solution on the
same independently solved D3 circular embedding. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HelicalTransfer.Projection
open Real Filter Matrix CircularCurve StringLax.Ordered
open scoped Topology Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
theorem actual_string_match {a:ℝ} (A:0<a) (m:ℤ):
    Tendsto (micro a m) atTop (𝓝 ((2:ℂ)*Real.cos (energy a (2*π*m)))) ∧
    Tendsto (fun w:ℝ=>(T (field w m ((2*π/a)*w)) (1:CircularCurve.Mat) (2*π)).trace)
      atTop (𝓝 ((2:ℂ)*Real.cos (energy a (2*π*m)))):=by
  refine ⟨actual_half_filled A m,?_⟩
  apply (physical_class_function A m).2.congr'
  filter_upwards [eventually_gt_atTop (a/(2*π)),eventually_gt_atTop (0:ℝ)] with w W W0
  have Z0:1<(2*π/a)*w:=by
    have D:= (div_lt_iff₀ (show 0<2*π by positivity)).mp W
    rw [div_mul_eq_mul_div];exact (lt_div_iff₀ A).mpr (by simpa [mul_comm,mul_left_comm,mul_assoc] using D)
  have Z:1-((2*π/a)*w)^2≠0:=by nlinarith
  have N:mag w m ((2*π/a)*w)≠0:=by unfold mag;positivity
  exact (exact_trace w ((2*π/a)*w) m Z N).symm
end AdS5CFT4.Perturbative.HelicalTransfer.Projection
#print axioms AdS5CFT4.Perturbative.HelicalTransfer.Projection.actual_string_match
