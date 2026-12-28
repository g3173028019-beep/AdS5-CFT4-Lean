import AdS5CFT4.Localization.SymmetricMeasuredResponse
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! # The symmetric SU(N) derivative is controlled by genuine secants
For a sequence of actual convex log-characters, pointwise value
convergence on positive κ and differentiability of its continuum
limit imply convergence of the finite-rank κ derivative. Two fixed
secant endpoints are chosen using the derivative of the limiting
function; no derivative-limit interchange is assumed.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SymmetricSlopeLimit

theorem secant_close {f:ℝ→ℝ}{x y ε:ℝ}(X:0<x)(E:0<ε)(D:HasDerivAt f y x):
    ∃a b:ℝ,0<a ∧ a<x ∧ x<b ∧ |slope f a x-y|<ε ∧ |slope f x b-y|<ε:=by
  have H:=D.tendsto_slope.eventually (Metric.ball_mem_nhds y E)
  have J:{z:ℝ|slope f x z∈Metric.ball y ε}∈𝓝[≠] x:=H
  obtain ⟨r,R,P⟩:=Metric.mem_nhdsWithin_iff.mp J
  let h:=min (r/2) (x/2)
  have H0:0<h:=lt_min (by positivity) (by positivity)
  have Hr:h<r:=(min_le_left _ _).trans_lt (by linarith)
  have Hx:h<x:=(min_le_right _ _).trans_lt (by linarith)
  have L:x-h∈Metric.ball x r ∩ ({x}:Set ℝ)ᶜ:=by
    constructor
    · rw [Metric.mem_ball,Real.dist_eq,show x-h-x=-h by ring,abs_neg,abs_of_pos H0]
      exact Hr
    · simp
      linarith
  have U:x+h∈Metric.ball x r ∩ ({x}:Set ℝ)ᶜ:=by
    constructor
    · rw [Metric.mem_ball,Real.dist_eq,show x+h-x=h by ring,abs_of_pos H0]
      exact Hr
    · simp
      exact H0.ne'
  have A:=P L
  have B:=P U
  change slope f x (x-h)∈Metric.ball y ε at A
  change slope f x (x+h)∈Metric.ball y ε at B
  rw [Metric.mem_ball,Real.dist_eq,slope_comm f x (x-h)] at A
  rw [Metric.mem_ball,Real.dist_eq] at B
  exact ⟨x-h,x+h,by linarith,by linarith,by linarith,A,B⟩

theorem slope_limit {f:ℕ→ℝ→ℝ}{F:ℝ→ℝ}{a b:ℝ}
    (A:Tendsto (fun n ↦f n a) atTop (𝓝 (F a)))
    (B:Tendsto (fun n ↦f n b) atTop (𝓝 (F b))):
    Tendsto (fun n ↦slope (f n) a b) atTop (𝓝 (slope F a b)):=by
  simp only [slope_def_field]
  exact (B.sub A).div_const _

theorem convex_derivative_limit (f:ℕ→ℝ→ℝ)(F:ℝ→ℝ){x y:ℝ}
    (X:0<x)(C:∀n,ConvexOn ℝ univ (f n))(D:∀n,Differentiable ℝ (f n))
    (V:∀t:ℝ,0<t→Tendsto (fun n ↦f n t) atTop (𝓝 (F t)))
    (H:HasDerivAt F y x):
    Tendsto (fun n ↦deriv (f n) x) atTop (𝓝 y):=by
  rw [Metric.tendsto_nhds]
  intro ε E
  obtain ⟨a,b,A,U,L,SA,SB⟩:=secant_close X (show 0<ε/2 by positivity) H
  have VA:=slope_limit (V a A) (V x X)
  have VB:=slope_limit (V x X) (V b (X.trans L))
  have PA:=Metric.tendsto_nhds.1 VA (ε/2) (by positivity)
  have PB:=Metric.tendsto_nhds.1 VB (ε/2) (by positivity)
  filter_upwards [PA,PB] with n H1 H2
  have Left: slope (f n) a x≤deriv (f n) x:=(C n).slope_le_deriv (mem_univ a) (mem_univ x) U (D n x)
  have Right:deriv (f n) x≤slope (f n) x b:=(C n).deriv_le_slope (mem_univ x) (mem_univ b) L (D n x)
  rw [Real.dist_eq] at H1 H2 ⊢
  rw [abs_lt] at H1 H2 SA SB ⊢
  exact ⟨by linarith [H1.1,SA.1],by linarith [H2.2,SB.2]⟩

open SymmetricMeasuredResponse

theorem actual_derivative (k:ℕ→ℕ)(F:ℝ→ℝ){x y:ℝ}(X:0<x)
    (V:∀t:ℝ,0<t→Tendsto (fun N ↦rate N (k N) t) atTop (𝓝 (F t)))
    (H:HasDerivAt F y x):
    Tendsto (fun N ↦deriv (rate N (k N)) x) atTop (𝓝 y):=
  convex_derivative_limit (fun N ↦rate N (k N)) F X
    (fun N ↦rate_convex N (k N)) (fun N ↦rate_diff N (k N)) V H

#print axioms convex_derivative_limit
#print axioms actual_derivative
end AdS5CFT4.Localization.SymmetricSlopeLimit
