import AdS5CFT4.Gauge.CurrentCylinderAbelJump
/-! All finite Fourier packets as actual real-time distribution
tests, including off-tower labels. This selected weak limit
does not assert a pointwise answer at the Abel singularities. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Abel
open Real Complex Filter Set MeasureTheory Finset
open scoped Topology Interval BigOperators
open Classical in
def signedWeight(A:ℝ)(l:ℕ)(k:ℤ):ℂ:=
    if ∃ n:ℕ,k=-(E l n:ℤ) then (A:ℂ)
    else if ∃ n:ℕ,k=(E l n:ℤ) then -(A:ℂ) else 0

theorem limit_each(A:ℝ)(l:ℕ)(k:ℤ):
    Tendsto (fun e=>smeared A e l k) (𝓝[>] (0:ℝ)) (𝓝 (signedWeight A l k)):=by
  classical
  by_cases h:∃n:ℕ,k=-(E l n:ℤ)
  · obtain ⟨n,rfl⟩:=h
    rw [signedWeight,if_pos ⟨n,rfl⟩]
    exact (true_discontinuity_limit A l n).1
  · rw [signedWeight,if_neg h]
    by_cases g:∃n:ℕ,k=(E l n:ℤ)
    · obtain ⟨n,rfl⟩:=g
      rw [if_pos ⟨n,rfl⟩]
      exact (true_discontinuity_limit A l n).2
    · rw [if_neg g]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with e he
      exact (actual_no_other_label (show 0<e from he) A l k fun n=>⟨fun hn=>g ⟨n,hn⟩,fun hn=>h ⟨n,hn⟩⟩).symm

def packet(K:Finset ℤ)(a:ℤ→ℂ)(t:ℝ):ℂ:=∑k∈K,a k*char (-k) t
def paired(A e:ℝ)(l:ℕ)(K:Finset ℤ)(a:ℤ→ℂ):ℂ:=
    ∫t in (0:ℝ)..1,jump A e l t*packet K a t

theorem actual_packet_pairing {e:ℝ}(ep:0<e)(A:ℝ)(l:ℕ)(K:Finset ℤ)(a:ℤ→ℂ):
    paired A e l K a=∑k∈K,a k*smeared A e l k:=by
  have H(k:ℤ):IntervalIntegrable (fun t=>a k*(jump A e l t*char (-k) t)) volume 0 1:=
    (continuous_const.mul ((jump_cont ep A l).mul (char_cont (-k)))).intervalIntegrable ..
  have E:(∫t in (0:ℝ)..1,jump A e l t*packet K a t)=∫t in (0:ℝ)..1,∑k∈K,a k*(jump A e l t*char (-k) t):=by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [packet]
    rw [mul_sum]
    apply sum_congr rfl;intro k _;ring
  rw [paired,E,intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,smeared]
  · exact fun k _=>H k

theorem actual_finite_distribution(A:ℝ)(l:ℕ)(K:Finset ℤ)(a:ℤ→ℂ):
    Tendsto (fun e=>paired A e l K a) (𝓝[>] (0:ℝ))
      (𝓝 (∑k∈K,a k*signedWeight A l k)):=by
  have H:=tendsto_finsetSum K (fun k _=>(limit_each A l k).const_mul (a k))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (actual_packet_pairing (show 0<e from he) A l K a).symm

#print axioms actual_packet_pairing
#print axioms actual_finite_distribution
end AdS5CFT4.Gauge.CurrentCylinder.Abel
