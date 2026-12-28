import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A noncommutative ordered-product convergence lemma for
the renormalized actual QSC vertical transfer. Finite
products are kept in their physical order; the commutative
infinite-product theorem cannot be used for these matrices. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Transfer
open Filter Finset
open scoped Topology

variable {R:Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]

def ordered (e:ℕ→R):ℕ→R
  | 0 => 1
  | n+1 => ordered e n*(1+e n)

theorem ordered_bound(e:ℕ→R)(n:ℕ):‖ordered e n‖≤Real.exp (∑k ∈ range n,‖e k‖):=by
  induction n with
  | zero => simp [ordered]
  | succ n ih => 
    rw [ordered,sum_range_succ,Real.exp_add]
    calc
      _≤‖ordered e n‖*‖1+e n‖:=norm_mul_le _ _
      _≤Real.exp (∑k ∈ range n,‖e k‖)*Real.exp ‖e n‖:=by
        apply mul_le_mul ih _ (norm_nonneg _) (Real.exp_pos _).le
        calc
          ‖1+e n‖≤1+‖e n‖:=by simpa only [norm_one] using norm_add_le (1:R) (e n)
          _≤Real.exp ‖e n‖:=by linarith [Real.add_one_le_exp ‖e n‖]

theorem ordered_total_bound(e:ℕ→R)(H:Summable (fun n=>‖e n‖))(n:ℕ):
    ‖ordered e n‖≤Real.exp (∑' k,‖e k‖):=
  (ordered_bound e n).trans (Real.exp_le_exp.mpr (H.sum_le_tsum _ (fun _ _=>norm_nonneg _)))

theorem ordered_step(e:ℕ→R)(H:Summable (fun n=>‖e n‖))(n:ℕ):
    dist (ordered e n) (ordered e (n+1))≤Real.exp (∑'k,‖e k‖)*‖e n‖:=by
  rw [dist_comm,dist_eq_norm,ordered, mul_add,mul_one,add_sub_cancel_left]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ordered_total_bound e H n) (norm_nonneg _))

theorem ordered_exists(e:ℕ→R)(H:Summable (fun n=>‖e n‖)):∃L:R,Tendsto (ordered e) atTop (𝓝 L):=by
  apply cauchySeq_tendsto_of_complete
  exact cauchySeq_of_dist_le_of_summable _ (ordered_step e H) (H.mul_left _)

def orderedLimit(e:ℕ→R):R:=by
  classical
  exact if h:Summable (fun n=>‖e n‖) then (ordered_exists e h).choose else 0

theorem ordered_tendsto(e:ℕ→R)(H:Summable (fun n=>‖e n‖)):
    Tendsto (ordered e) atTop (𝓝 (orderedLimit e)):=by
  rw [orderedLimit,dif_pos H]
  exact (ordered_exists e H).choose_spec

theorem ordered_tail(e:ℕ→R)(H:Summable (fun n=>‖e n‖))(n:ℕ):
    dist (ordered e n) (orderedLimit e)≤
      ∑'m,Real.exp (∑'k,‖e k‖)*‖e (n+m)‖:=
  dist_le_tsum_of_dist_le_of_tendsto _ (ordered_step e H) (H.mul_left _) (ordered_tendsto e H) n

theorem ordered_append_first(e:ℕ→R)(n:ℕ):
    ordered e (n+1)=(1+e 0)*ordered (fun k=>e (k+1)) n:=by
  induction n with
  | zero => simp [ordered]
  | succ n ih => rw [ordered,ih,ordered,mul_assoc]

theorem ordered_limit_shift(e:ℕ→R)(H:Summable (fun n=>‖e n‖)):
    orderedLimit e=(1+e 0)*orderedLimit (fun k=>e (k+1)):=by
  have Hs:Summable (fun n=>‖e (n+1)‖):=H.comp_injective (add_left_injective 1)
  have A: Tendsto (fun n=>ordered e (n+1)) atTop (𝓝 (orderedLimit e)):=
    (ordered_tendsto e H).comp (tendsto_add_atTop_nat 1)
  have B:= (ordered_tendsto (fun k=>e (k+1)) Hs).const_mul (1+e 0)
  exact tendsto_nhds_unique A (B.congr (fun n=>(ordered_append_first e n).symm))

#print axioms ordered_tendsto
#print axioms ordered_tail
#print axioms ordered_limit_shift
end AdS5CFT4.Perturbative.QSC.Transfer
