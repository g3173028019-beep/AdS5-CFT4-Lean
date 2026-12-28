import AdS5CFT4.Gauge.CurrentCylinderKillingAbelTest
/-! The selected transverse ℓ=1 Abel discontinuity on every finite
Fourier packet, with the actual quadratic global Maxwell residues.
This is a genuine weak limit of measured period integrals. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Killing.AbelVector
open Real Complex Filter Set MeasureTheory Finset
open AdS5CFT4.Gauge.CurrentCylinder.Abel (E char char_cont packet)
open scoped Topology Interval BigOperators
def modeIndex(k:ℤ):ℕ:=(k.natAbs-4)/2
lemma modeIndex_pos(n:ℕ):modeIndex (E 2 n:ℤ)=n:=by
  unfold modeIndex E
  simp;omega
lemma modeIndex_neg(n:ℕ):modeIndex (-(E 2 n:ℤ))=n:=by
  unfold modeIndex E
  simp;omega
open Classical in
def signedWeight(A:ℝ)(k:ℤ):ℂ:=
    if ∃n:ℕ,k=-(E 2 n:ℤ) then ((A*w (modeIndex k):ℝ):ℂ)
    else if ∃n:ℕ,k=(E 2 n:ℤ) then -((A*w (modeIndex k):ℝ):ℂ) else 0

theorem limit_each(A:ℝ)(k:ℤ):
    Tendsto (fun e=>smeared A e k) (𝓝[>] (0:ℝ)) (𝓝 (signedWeight A k)):=by
  classical
  by_cases h:∃n:ℕ,k=-(E 2 n:ℤ)
  · obtain ⟨n,rfl⟩:=h
    rw [signedWeight,if_pos ⟨n,rfl⟩,modeIndex_neg]
    exact (actual_limits A n).1
  · rw [signedWeight,if_neg h]
    by_cases g:∃n:ℕ,k=(E 2 n:ℤ)
    · obtain ⟨n,rfl⟩:=g
      rw [if_pos ⟨n,rfl⟩,modeIndex_pos]
      exact (actual_limits A n).2
    · rw [if_neg g]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with e he
      exact (no_other (show 0<e from he) A k fun n=>⟨fun hn=>g ⟨n,hn⟩,fun hn=>h ⟨n,hn⟩⟩).symm

def paired(A e:ℝ)(K:Finset ℤ)(a:ℤ→ℂ):ℂ:=∫t in (0:ℝ)..1,jump A e t*packet K a t
theorem actual_packet_pairing {e:ℝ}(ep:0<e)(A:ℝ)(K:Finset ℤ)(a:ℤ→ℂ):
    paired A e K a=∑k∈K,a k*smeared A e k:=by
  have H(k:ℤ):IntervalIntegrable (fun t=>a k*(jump A e t*char (-k) t)) volume 0 1:=
    (continuous_const.mul ((jump_cont ep A).mul (char_cont (-k)))).intervalIntegrable ..
  have E:(∫t in (0:ℝ)..1,jump A e t*packet K a t)=∫t in (0:ℝ)..1,∑k∈K,a k*(jump A e t*char (-k) t):=by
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
theorem actual_finite_distribution(A:ℝ)(K:Finset ℤ)(a:ℤ→ℂ):
    Tendsto (fun e=>paired A e K a) (𝓝[>] (0:ℝ)) (𝓝 (∑k∈K,a k*signedWeight A k)):=by
  apply (tendsto_finsetSum K (fun k _=>(limit_each A k).const_mul (a k))).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (actual_packet_pairing (show 0<e from he) A K a).symm
theorem actual_bulk_weight {L g2:ℝ}(lp:0<L)(gp:0<g2)(n:ℕ):
    signedWeight (4*L/g2) (-(E 2 n:ℤ))=
      ((AdS5CFT4.Gauge.GlobalMaxwell.Residue.poleWeight L g2 1 n:ℝ):ℂ):=by
  rw [signedWeight,if_pos ⟨n,rfl⟩,modeIndex_neg,AdS5CFT4.Gauge.GlobalMaxwell.Residue.true_pole_weight lp gp]
  unfold w
  push_cast
  ring
#print axioms actual_finite_distribution
#print axioms actual_bulk_weight
end AdS5CFT4.Gauge.CurrentCylinder.Killing.AbelVector
