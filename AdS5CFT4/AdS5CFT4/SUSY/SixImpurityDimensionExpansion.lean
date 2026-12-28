import AdS5CFT4.SUSY.SixImpurityRootBranch
/-! Actual two-loop coefficient in the original BKS dimension
normalization t=λ/(16π²), Δ=6+4tω(t). The finite-coupling
claim is strictly a selected truncated local branch. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Filter
open scoped Topology
def dimensionRead (f:ℝ→ℝ)(t:ℝ):ℝ:=6+4*t*f t

theorem dimension_two_loop_limit {n x:ℝ}(h:4≤n)(H:p0 n x=0):
    ∃f:ℝ→ℝ,f 0=x ∧
      (∀ᶠ t in 𝓝 0,char n t (f t)=0) ∧
      Tendsto (fun t=>(dimensionRead f t-6-4*x*t)/t^2) (𝓝[≠] 0)
        (𝓝 (-4*p1 n x/prime0 n x)):=by
  obtain ⟨f,f0,D,R⟩:=selected_real_branch h H
  refine ⟨f,f0,R,?_⟩
  have L:=hasDerivAt_iff_tendsto_slope.mp D
  rw [slope_fun_def_field,f0] at L
  simp only [sub_zero] at L
  have E:=L.const_mul 4
  convert E.congr' ?_ using 1
  · ring
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have T:t≠0:=ht
    unfold dimensionRead
    field_simp [T]
    ring
#print axioms dimension_two_loop_limit
end AdS5CFT4.SUSY.SixImpurity
