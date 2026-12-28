import AdS5CFT4.Perturbative.QSCOrderedTransferLimit
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! A summable common majorant for the actual ordered
noncommutative transfer errors yields uniform
convergence. This will allow complex holomorphy of
the actual QSC mixed matrix, not just each orbit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Transfer
open Filter Finset
open scoped Topology
variable {R X:Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]

theorem ordered_uniform_tail(e:ℕ→R)(d:ℕ→ℝ)(H:Summable d)(D:∀n,‖e n‖≤d n)(n:ℕ):
    dist (ordered e n) (orderedLimit e)≤
      ∑'m,Real.exp (∑'k,d k)*d (n+m):=by
  have S:Summable (fun k=>‖e k‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) D H
  have U:∑'k,‖e k‖≤∑'k,d k:=S.tsum_le_tsum D H
  have C:∀j,dist (ordered e j) (ordered e (j+1))≤Real.exp (∑'k,d k)*d j:=
    fun j=>(ordered_step e S j).trans (mul_le_mul (Real.exp_le_exp.mpr U) (D j) (norm_nonneg _)
      (Real.exp_nonneg _))
  exact dist_le_tsum_of_dist_le_of_tendsto _ C (H.mul_left _) (ordered_tendsto e S) n

theorem sum_tail_tends_zero(d:ℕ→ℝ)(D:Summable d):
    Tendsto (fun n:ℕ=>∑'m,d (n+m)) atTop (𝓝 0):=by
  have E(n:ℕ):(∑'m,d (n+m))=(∑'m,d m)-∑m∈range n,d m:=by
    have H:=D.sum_add_tsum_nat_add n
    simp_rw [Nat.add_comm n]
    linarith
  rw [show (fun n:ℕ=>∑'m,d (n+m))=(fun n:ℕ=>(∑'m,d m)-∑m∈range n,d m) by funext n;exact E n]
  simpa using (tendsto_const_nhds (x:=∑'m,d m)).sub D.hasSum.tendsto_sum_nat

theorem ordered_uniform(e:X→ℕ→R)(d:ℕ→ℝ)(H:Summable d)(s:Set X)
    (D:∀x∈s,∀n,‖e x n‖≤d n):
    TendstoUniformlyOn (fun n x=>ordered (e x) n) (fun x=>orderedLimit (e x)) atTop s:=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε E
  have T:=sum_tail_tends_zero (fun n=>Real.exp (∑'k,d k)*d n) (H.mul_left _)
  filter_upwards [(tendsto_order.1 T).2 ε E] with n N x Xmem
  rw [dist_comm]
  exact (ordered_uniform_tail (e x) d H (D x Xmem) n).trans_lt N

theorem ordered_close_identity(e:ℕ→R)(H:Summable (fun n=>‖e n‖)):
    ‖orderedLimit e-1‖≤Real.exp (∑'k,‖e k‖)*(∑'k,‖e k‖):=by
  have U:=ordered_tail e H 0
  rw [ordered,dist_comm,dist_eq_norm] at U
  simpa only [zero_add,tsum_mul_left] using U

#print axioms ordered_uniform_tail
#print axioms ordered_uniform
#print axioms ordered_close_identity
end AdS5CFT4.Perturbative.QSC.Transfer
