import AdS5CFT4.Localization.GapBorelRankRecurrence
import AdS5CFT4.Localization.GapBorelLowRanks
import AdS5CFT4.Localization.JacobiRankActual
/-! # Independent Jacobi radial recurrence including original finite-rank seed -/
noncomputable section
open Real Polynomial Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.GapRank
open GapBorel
abbrev jacB:=DGWRankPolynomial.B
theorem jacB_diff(N:ℕ){t:ℝ}(T:0<t):DifferentiableAt ℝ (jacB N) t:=by
  change DifferentiableAt ℝ (DGWRankJet.rat (DGWRankPolynomial.Q N) (2*N+1)) t
  exact (DGWRankJet.rat_D (DGWRankPolynomial.Q N) (2*N+1) (show 1+t≠0 by positivity)).differentiableAt
theorem jacB_second_diff(N:ℕ){t:ℝ}(T:0<t):DifferentiableAt ℝ (deriv (jacB N)) t:=by
  change DifferentiableAt ℝ (deriv (DGWRankJet.rat (DGWRankPolynomial.Q N) (2*N+1))) t
  have E:deriv (DGWRankJet.rat (DGWRankPolynomial.Q N) (2*N+1))=ᶠ[𝓝 t] DGWRankJet.rat (DGWRankJet.jet (DGWRankPolynomial.Q N) (2*N+1)) (2*N+2):=by
    filter_upwards [lt_mem_nhds T] with x X
    exact (DGWRankJet.rat_D (DGWRankPolynomial.Q N) (2*N+1) (show 1+x≠0 by positivity)).deriv
  exact (DGWRankJet.rat_D (DGWRankJet.jet (DGWRankPolynomial.Q N) (2*N+1)) (2*N+2)
    (show 1+t≠0 by positivity)).differentiableAt.congr_of_eventuallyEq E

theorem jacB_radial(N:ℕ){t:ℝ}(T:0<t):
    t*deriv (deriv (fun x:ℝ↦x*jacB N x)) t=
      t^2*deriv (deriv (jacB N)) t+2*t*deriv (jacB N) t:=by
  have E:deriv (fun x:ℝ↦x*jacB N x)=ᶠ[𝓝 t] (fun x↦jacB N x+x*deriv (jacB N) x):=by
    filter_upwards [lt_mem_nhds T] with x X
    have H:=((hasDerivAt_id' x).fun_mul (jacB_diff N X).hasDerivAt).deriv
    simpa using H
  have H:=((jacB_diff N T).hasDerivAt.fun_add ((hasDerivAt_id' t).fun_mul (jacB_second_diff N T).hasDerivAt)).deriv
  rw [E.deriv_eq,H]
  ring

theorem jac_rank(n:ℕ){t:ℝ}(T:0<t)(H:t≠1):
    t^2*deriv (deriv (jacB (n+3))) t+2*t*deriv (jacB (n+3)) t=
      R (n+1) (jacB (n+4) t) (jacB (n+3) t) (jacB (n+2) t):=by
  cases n with
  | zero=>
    rw [←jacB_radial 3 T,DGWRankExamples.rank34 T]
    unfold R
    norm_num
  | succ n=>
    have E:=JacobiRank.jacobi_rank_actual n T H
    unfold R
    push_cast at E ⊢
    unfold jacB JacobiRank.jacB at *
    linear_combination (norm:=ring_nf) E

#print axioms jac_rank
end AdS5CFT4.Localization.GapRank
