import AdS5CFT4.Gauge.HoleographicDiscreteStep
/-! Actual uniform adjacent-overlap entropy sum tends to the
continuum differential entropy integral with explicit O(1/n)
error for a sufficiently regular selected ordered strip family.
If neighbors backtrack, an oriented prescription is needed;
we do not silently use the ordered intersection formula there. -/
noncomputable section
namespace AdS5CFT4.Gauge.Holeography
open Real Filter Finset Set MeasureTheory
open scoped Topology BigOperators

def sample(n k:ℕ):ℝ:=(k:ℝ)/(n:ℝ)
def discrete(S w R:ℝ→ℝ)(n:ℕ):ℝ:=
  ∑k∈Finset.range n,
    (S (w (sample n (k+1)))-S (w (sample n (k+1))-(R (sample n (k+1))-R (sample n k))))

def actualIntersectionSum(S w R:ℝ→ℝ)(n:ℕ):ℝ:=
  ∑k∈Finset.range n,
    (S (w (sample n (k+1)))-
      S (overlapWidth (R (sample n (k+1))-w (sample n (k+1))) (R (sample n k))
           (R (sample n k)-w (sample n k)) (R (sample n (k+1)))))

theorem true_adjacent_entropy_sum(S w R:ℝ→ℝ)(n:ℕ)
    (leftOrder:∀k<n,R (sample n k)-w (sample n k)≤R (sample n (k+1))-w (sample n (k+1)))
    (rightOrder:∀k<n,R (sample n k)≤R (sample n (k+1)))
    (overlap:∀k<n,R (sample n (k+1))-w (sample n (k+1))≤R (sample n k)):
    actualIntersectionSum S w R n=discrete S w R n:=by
  unfold actualIntersectionSum discrete
  apply Finset.sum_congr rfl
  intro k hk
  have K:=Finset.mem_range.mp hk
  rw [(actual_overlap_ordered (leftOrder k K) (rightOrder k K) (overlap k K)).1]
  congr 2 <;>ring

theorem step_size {n k:ℕ}(np:0<n):sample n (k+1)-sample n k=1/(n:ℝ):=by
  unfold sample
  push_cast
  ring

theorem sample_bounded {n k:ℕ}(np:0<n)(hk:k≤n):sample n k∈Icc (0:ℝ) 1:=by
  unfold sample
  exact ⟨by positivity,(div_le_iff₀ (by exact_mod_cast np:0<(n:ℝ))).mpr (by rw [one_mul];exact_mod_cast hk)⟩

theorem explicit_partition_error {S P R J w:ℝ→ℝ}{Ks Kw M:ℝ}
    (hs:0≤Ks)(hw:0≤Kw)(hm:0≤M)
    (DS:∀u,HasDerivAt S (P u) u)(DP:Continuous P)
    (DR:∀q,HasDerivAt R (J q) q)(DJ:Continuous J)(DW:Continuous w)
    (Lips:∀x y,|P x-P y|≤Ks*|x-y|)
    (Lipw:∀x y,|w x-w y|≤Kw*|x-y|)
    (bounded:∀t∈Icc (0:ℝ) 1,0≤J t∧J t≤M)
    (n:ℕ)(np:0<n):
    |discrete S w R n-(∫t in (0:ℝ)..1,P (w t)*J t)|≤(Ks*M^2+Ks*Kw*M)/(n:ℝ):=by
  let f:ℝ→ℝ:=fun t=>P (w t)*J t
  have cont:Continuous f:=(DP.comp DW).mul DJ
  have sumI:∑k∈Finset.range n,∫t in sample n k..sample n (k+1),f t=∫t in (0:ℝ)..1,f t:=by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a:=sample n) (fun k hk=>cont.intervalIntegrable _ _)]
    rw [show sample n 0=0 by simp [sample],show sample n n=1 by unfold sample;field_simp [show (n:ℝ)≠0 by exact_mod_cast np.ne']]
  let d:ℕ→ℝ:=fun k=>S (w (sample n (k+1)))-S (w (sample n (k+1))-(R (sample n (k+1))-R (sample n k)))
  have err:∀k∈Finset.range n,|d k-(∫t in sample n k..sample n (k+1),f t)|≤
      (Ks*M^2+Ks*Kw*M)*(1/(n:ℝ))^2:=by
    intro k hk
    have K:=Finset.mem_range.mp hk
    have hA:=sample_bounded np K.le
    have hB:=sample_bounded np K
    have order:sample n k≤sample n (k+1):=by
      have S:=step_size (k:=k) np
      have H:0<1/(n:ℝ):=by positivity
      linarith
    have H:=actual_step_bound hs hw hm order DS DP DR DJ DW Lips Lipw
      (fun t ht=>bounded t ⟨hA.1.trans ht.1,ht.2.trans hB.2⟩)
    rw [step_size np] at H
    exact H
  change |(∑k∈Finset.range n,d k)-(∫t in (0:ℝ)..1,f t)|≤_
  rw [←sumI,←Finset.sum_sub_distrib]
  calc
    _≤∑k∈Finset.range n,|d k-(∫t in sample n k..sample n (k+1),f t)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑k∈Finset.range n,(Ks*M^2+Ks*Kw*M)*(1/(n:ℝ))^2:=Finset.sum_le_sum err
    _=(Ks*M^2+Ks*Kw*M)/(n:ℝ):=by
      norm_num
      field_simp [show (n:ℝ)≠0 by exact_mod_cast np.ne']

theorem genuine_boundary_limit {S P R J w:ℝ→ℝ}{Ks Kw M:ℝ}
    (hs:0≤Ks)(hw:0≤Kw)(hm:0≤M)
    (DS:∀u,HasDerivAt S (P u) u)(DP:Continuous P)
    (DR:∀q,HasDerivAt R (J q) q)(DJ:Continuous J)(DW:Continuous w)
    (Lips:∀x y,|P x-P y|≤Ks*|x-y|)
    (Lipw:∀x y,|w x-w y|≤Kw*|x-y|)
    (bounded:∀t∈Icc (0:ℝ) 1,0≤J t∧J t≤M)
    (leftOrder:∀n k,k<n→R (sample n k)-w (sample n k)≤R (sample n (k+1))-w (sample n (k+1)))
    (rightOrder:∀n k,k<n→R (sample n k)≤R (sample n (k+1)))
    (overlap:∀n k,k<n→R (sample n (k+1))-w (sample n (k+1))≤R (sample n k)):
    Tendsto (actualIntersectionSum S w R) atTop (𝓝 (∫t in (0:ℝ)..1,P (w t)*J t)):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have Z:Tendsto (fun n:ℕ=>(Ks*M^2+Ks*Kw*M)/(n:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ Z
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  rw [Real.norm_eq_abs,true_adjacent_entropy_sum S w R n (leftOrder n) (rightOrder n) (overlap n)]
  exact explicit_partition_error hs hw hm DS DP DR DJ DW Lips Lipw bounded n np

#print axioms true_adjacent_entropy_sum
#print axioms explicit_partition_error
#print axioms genuine_boundary_limit
end AdS5CFT4.Gauge.Holeography
