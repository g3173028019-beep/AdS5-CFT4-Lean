import Mathlib
/-! General real chain rule for the SO coupling λ=2 μ², μ>0. -/
open Real
namespace AdS5CFT4.Localization.OrientifoldCouplingChain
theorem root_D{μ:ℝ}(M:0<μ):
    HasDerivAt (fun t:ℝ↦sqrt (t/2)) (1/(4*μ)) (2*μ^2):=by
  have I:HasDerivAt (fun t:ℝ↦t/2) (1/2) (2*μ^2):=(hasDerivAt_id' (2*μ^2)).div_const 2
  have E:sqrt (2*μ^2/2)=μ:=by rw [show 2*μ^2/2=μ^2 by ring,sqrt_sq M.le]
  convert I.sqrt (show 2*μ^2/2≠0 by positivity) using 1
  rw [E]
  field_simp [M.ne'] <;> norm_num

theorem chain{f:ℝ→ℝ}{μ d:ℝ}(M:0<μ)(D:HasDerivAt f d μ):
    HasDerivAt (fun t:ℝ↦f (sqrt (t/2))) (d/(4*μ)) (2*μ^2):=by
  have A:HasDerivAt f d (sqrt (2*μ^2/2)):=by rwa [show sqrt (2*μ^2/2)=μ by rw [show 2*μ^2/2=μ^2 by ring,sqrt_sq M.le]]
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using A.comp (2*μ^2) (root_D M)
#print axioms root_D
#print axioms chain
end AdS5CFT4.Localization.OrientifoldCouplingChain
