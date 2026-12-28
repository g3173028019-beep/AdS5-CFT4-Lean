import AdS5CFT4.Localization.GapBorelJacobiRadial
/-! # Complete finite-rank equality of the measured Gaussian Borel kernel and the original Jacobi kernel
Both rank recurrences are now independent kernel theorems, and both
rank-two/rank-three values were directly computed from their respective
finite definitions. Induction uses actual local first/second derivatives
of the already established lower rank equality; continuity handles
the removable Jacobi chart point t=1.
-/
noncomputable section
open Real Polynomial Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.GapRank
open GapBorel
theorem compare_away(n:ℕ):∀t:ℝ,0<t → t≠1 → generatedB n t=jacB (n+2) t:=by
  induction n using Nat.twoStepInduction with
  | zero=>intro t T H;exact generated2 T.le
  | one=>intro t T H;exact generated3 T.le
  | more n ih A=>
    intro t T H
    have B:=ih t T H
    have E(x:ℝ)(X:0<x)(J:x≠1):generatedB (n+1)=ᶠ[𝓝 x] jacB (n+3):=by
      filter_upwards [lt_mem_nhds X,IsOpen.eventually_mem isOpen_compl_singleton (show x∈({1}:Set ℝ)ᶜ from J)] with y Y K
      exact A y Y K
    have D:deriv (generatedB (n+1))=ᶠ[𝓝 t] deriv (jacB (n+3)):=by
      filter_upwards [lt_mem_nhds T,IsOpen.eventually_mem isOpen_compl_singleton (show t∈({1}:Set ℝ)ᶜ from H)] with x X J
      exact (E x X J).deriv_eq
    have J:=generated_rank n T
    rw [(E t T H).deriv_eq,D.deriv_eq,jac_rank n T H,A t T H,B] at J
    unfold R at J
    push_cast at J
    have N:(n+3:ℝ)*(n+2)≠0:=by positivity
    apply (mul_left_cancel₀ N)
    linear_combination (norm:=ring_nf) -J

theorem generated_cont(n:ℕ){t:ℝ}(T:0<t):ContinuousAt (generatedB n) t:=by
  rw [show generatedB n=liftWeight (JointHermite.gapPolynomial (n+2)) from (funext (lift_generated n)).symm]
  change ContinuousAt (fun x:ℝ↦∑k∈(JointHermite.gapPolynomial (n+2)).support,
    (JointHermite.gapPolynomial (n+2)).coeff k*weight k x) t
  apply DifferentiableAt.continuousAt (𝕜:=ℝ)
  exact DifferentiableAt.fun_sum (fun k _↦(weight_diff k T).const_mul _)

theorem all_rank_Jacobi(n:ℕ){t:ℝ}(T:0<t):generatedB n t=jacB (n+2) t:=by
  by_cases H:t=1
  · subst t
    have A:ContinuousAt (generatedB n) (1:ℝ):=generated_cont n (by norm_num)
    have B:ContinuousAt (jacB (n+2)) (1:ℝ):=(jacB_diff (n+2) (by norm_num)).continuousAt
    have E:generatedB n=ᶠ[𝓝[≠] (1:ℝ)] jacB (n+2):=by
      filter_upwards [((lt_mem_nhds (show (0:ℝ)<1 by norm_num))).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x X J
      exact compare_away n x X J
    letI : NeBot (𝓝[≠] (1:ℝ)) := inferInstance
    exact tendsto_nhds_unique_of_eventuallyEq (A.tendsto.mono_left nhdsWithin_le_nhds)
      (B.tendsto.mono_left nhdsWithin_le_nhds) E
  · exact compare_away n t T H
#print axioms compare_away
#print axioms all_rank_Jacobi
end AdS5CFT4.Localization.GapRank
