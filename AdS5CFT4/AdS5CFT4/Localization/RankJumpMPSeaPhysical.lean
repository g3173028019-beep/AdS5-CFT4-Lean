import AdS5CFT4.Localization.RankJumpMPSeaLimit
import AdS5CFT4.Localization.RankJumpMPPhysical
/-! Actual original Gaussian-regulated moment ratio converges at
fixed remaining rank for every power, followed by the filled sea
large-rank moment limit. The regulator removal is ordered first. -/
noncomputable section
open Finset MvPolynomial MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpMP
open RankJumpShifted

def tracePower(N p:ℕ):MvPolynomial (Fin N) ℝ:=∑j:Fin N,(MvPolynomial.X j)^p

theorem power_marked_point{N:ℕ}(x:cartan N)(p:ℕ)(j:Fin N):
    (∏i:Fin N,(powerMark p j i).eval (x i))=(x j)^p:=by
  rw [prod_eq_single j]
  · simp [powerMark]
  · intro i I D
    simp [powerMark,D]
  · simp

theorem physical_power_marked(N:ℕ)(odd:Bool)(m p:ℕ)(j:Fin N):
    regulated odd m ((MvPolynomial.X j)^p) 0=source N odd m (powerMark p j):=by
  unfold regulated raw regulator source
  simp_rw [power_marked_point]
  simp

theorem physical_power_trace(N:ℕ)(odd:Bool)(m p:ℕ):
    regulated odd m (tracePower N p) 0=∑j:Fin N,source N odd m (powerMark p j):=by
  simp_rw [←physical_power_marked]
  unfold tracePower regulated raw regulator
  simp only [neg_zero,zero_mul,Real.exp_zero,mul_one,map_sum,map_pow,eval_X]
  simp_rw [mul_sum,sum_mul]
  rw [integral_finsetSum]
  intro j _
  have H:=actual_undamped_weyl_I (N:=N) odd m ((MvPolynomial.X j)^p)
  rw [←volume_pi] at H
  simpa using H

theorem physical_order_first(N:ℕ)(odd:Bool)(m p:ℕ):
    Tendsto (fun h:ℝ=>momentRatio odd m (tracePower N p) h/(N:ℝ)^(p+1))
      (𝓝[>] (0:ℝ)) (𝓝 (seaMoment N odd m p)):=by
  have H:=(normalized_limit odd m (tracePower N p)).div_const ((N:ℝ)^(p+1))
  unfold momentRatio at H
  rw [physical_power_trace,actual_partition,←partition_exact] at H
  unfold seaMoment
  exact H

theorem physical_order_second(odd:Bool)(m p:ℕ):
    Tendsto (fun N:ℕ=>seaMoment N odd m (2*p)) atTop
      (𝓝 (((2*p).choose p:ℝ)/(4^p*(2*(p:ℝ)+1)))):=seaMoment_even odd m p

#print axioms physical_order_first
#print axioms physical_order_second
end AdS5CFT4.Localization.RankJumpMP
