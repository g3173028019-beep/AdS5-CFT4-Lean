import AdS5CFT4.Localization.RankJumpMPSecond
/-! Original Gaussian-regulated Komatsu–Wang finite-color
quadratic trace insertion at fixed flux and remaining rank.
Use the previously checked normalization limit on its literal
multivariate source, now with an evaluated strong endpoint. -/
noncomputable section
open Finset MvPolynomial MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpMP
open RankJumpShifted

def traceTwo(N:ℕ):MvPolynomial (Fin N) ℝ:=∑j:Fin N,(MvPolynomial.X j)^2

theorem marked_point{N:ℕ}(x:cartan N)(j:Fin N):
    (∏i:Fin N,(marked j i).eval (x i))=(x j)^2:=by
  rw [prod_eq_single j]
  · simp [marked]
  · intro i I D
    simp [marked,D]
  · simp

theorem physical_marked(N:ℕ)(odd:Bool)(m:ℕ)(j:Fin N):
    regulated odd m ((MvPolynomial.X j)^2) 0=source N odd m (marked j):=by
  unfold regulated raw regulator source
  simp_rw [marked_point]
  simp

theorem physical_trace(N:ℕ)(odd:Bool)(m:ℕ):
    regulated odd m (traceTwo N) 0=∑j:Fin N,source N odd m (marked j):=by
  simp_rw [←physical_marked]
  unfold traceTwo regulated raw regulator
  simp only [neg_zero,zero_mul,Real.exp_zero,mul_one,map_sum,map_pow,eval_X]
  simp_rw [mul_sum,sum_mul]
  rw [integral_finsetSum]
  intro j _
  have H:=actual_undamped_weyl_I (N:=N) odd m ((MvPolynomial.X j)^2)
  rw [←volume_pi] at H
  simpa using H

theorem physical_strong_limit(N:ℕ)(odd:Bool)(m:ℕ):
    Tendsto (momentRatio odd m (traceTwo N)) (𝓝[>] (0:ℝ))
      (𝓝 ((N:ℝ)*(2*(N:ℝ)^2+3*((exponent odd m:ℝ)-1)*N+1)/12)):=by
  have H:=normalized_limit odd m (traceTwo N)
  unfold momentRatio at H
  rw [physical_trace,actual_partition,←partition_exact,measured_trace] at H
  exact H

#print axioms physical_strong_limit
end AdS5CFT4.Localization.RankJumpMP
