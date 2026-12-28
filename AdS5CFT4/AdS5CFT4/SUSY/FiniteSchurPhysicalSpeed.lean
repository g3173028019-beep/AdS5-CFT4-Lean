import AdS5CFT4.SUSY.FiniteSchurHorizontalBound
import AdS5CFT4.SUSY.FiniteSchurOPETensorNorm
/-! The physically constructed selected branch has bounded
horizontal speed from its actual measured marginal operator.
Certified initial-gap neighborhood conditions imply the full
spectral gap, so no new inverse-gap assumption is introduced. -/
noncomputable section
open BigOperators Matrix Filter Real
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_physical_horizontal_speed(H C:ℝ→HMat I)(E:ℝ→ℝ)(v:ℝ→Option I→ℂ)
    (t e g:ℝ)(hg:0<g)(hH:(H t).IsHermitian)
    (he:∀ᶠ u in 𝓝 t,H u *ᵥ v u=(E u:ℂ) • v u)(N:normVecSq (v t)=1)
    (dE:HasDerivAt E e t)(dH:∀i j,HasDerivAt (fun u=>H u i j) (marginalMatrix (C t) i j) t)
    (dv:∀i,DifferentiableAt ℝ (fun u=>v u i) t)
    (G:∀i,g≤|seedEnergy (H t)-compE (H t) hH i|)
    (B:∑i,couplingWeight (measuredCoupling (H t) hH) i≤g^2/16)
    (W:E t∈window (seedEnergy (H t)) g):
    stateSize (horizontalVec v t)≤(16*π^2/(3*g))*stateSize (C t *ᵥ v t):=by
  obtain ⟨gap,simple⟩:=actual_full_selected_gap (H t) hH g (E t) hg G B (v t) N he.self_of_nhds W
  have Hsq:=actual_horizontal_gap_bound H C E v t e (3*g/8) (by positivity) hH he dE dH dv N gap simple
  have Hs:=Real.sqrt_le_sqrt Hsq
  have sqr:4*π^4/(3*g/8)^2=(16*π^2/(3*g))^2:=by ring
  rw [sqr,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at Hs
  exact Hs

#print axioms actual_physical_horizontal_speed
end AdS5CFT4.SUSY.FiniteSchur
