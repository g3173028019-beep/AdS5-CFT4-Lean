import AdS5CFT4.Localization.SchurGasSpaced
/-! Actual spaced canonical partition and its fixed-rank hot limit.
One occupied mode forbids at most three possible next modes.
All absolute sums use the original positive measured gas, not an
unjustified independent-particle replacement. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas

theorem spaced_split(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    spacedPartition (n+1) r=
      ∑'a:Fin n→ℤ,spacedOccupation r a*(total r-∑p∈blocked a,lambda r p):=by
  let F:((Fin n→ℤ)×ℤ)→ℝ:=fun p=>spacedOccupation r (splitAssign n p)
  have S:Summable F:=(spaced_summable (n+1) R R1).comp_injective (splitAssign n).injective
  unfold spacedPartition
  rw [←(splitAssign n).tsum_eq (spacedOccupation r)]
  change (∑'p,F p)=_
  rw [S.tsum_prod]
  have E(a:Fin n→ℤ):(∑'p:ℤ,F (a,p))=
      spacedOccupation r a*(total r-∑p∈blocked a,lambda r p):=by
    simp_rw [F,split_apply,spaced_conservation]
    rw [tsum_mul_left,spaced_vacant_sum R R1]
  simp_rw [E]
theorem spaced_bounds(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    (total r-3*(n:ℝ)/2)*spacedPartition n r ≤ spacedPartition (n+1) r ∧
      spacedPartition (n+1) r ≤ total r*spacedPartition n r:=by
  have S:=spaced_summable n R R1
  let F:((Fin n→ℤ)×ℤ)→ℝ:=fun p=>spacedOccupation r (splitAssign n p)
  have U:Summable F:=(spaced_summable (n+1) R R1).comp_injective (splitAssign n).injective
  have J:Summable (fun a:Fin n→ℤ=>spacedOccupation r a*(total r-∑p∈blocked a,lambda r p)):=by
    have E(a:Fin n→ℤ):(∑'p:ℤ,F (a,p))=
        spacedOccupation r a*(total r-∑p∈blocked a,lambda r p):=by
      simp_rw [F,split_apply,spaced_conservation]
      rw [tsum_mul_left,spaced_vacant_sum R R1]
    simpa only [E] using U.prod
  rw [spaced_split n R R1]
  unfold spacedPartition
  rw [←tsum_mul_left,←tsum_mul_left]
  constructor
  · apply (S.mul_left _).tsum_le_tsum _ J
    intro a
    rw [mul_comm (total r-3*(n:ℝ)/2)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (blocked_weight_le R a).2 _) (spaced_nonneg_bound R a).1
  · apply J.tsum_le_tsum _ (S.mul_left _)
    intro a
    rw [mul_comm (total r)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (blocked_weight_le R a).1) (spaced_nonneg_bound R a).1

theorem hot_spaced_partition(n:ℕ):
    Tendsto (fun b:ℝ=>b^n*spacedPartition n (exp (-b))) (𝓝[>] 0) (𝓝 ((π/4)^n)):=by
  induction n with
  | zero=>
    have E(b:ℝ):spacedPartition 0 (exp (-b))=1:=by
      have H:∀a:Fin 0→ℤ,spaced a:=fun a=>⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
      have J:∀a:Fin 0→ℤ,Function.Injective a:=fun a=>(H a).1
      unfold spacedPartition spacedOccupation occupation productWeight
      simp [H,J]
    simpa [E] using (tendsto_const_nhds : Tendsto (fun _:ℝ=>(1:ℝ)) _ (𝓝 1))
  | succ n ih=>
    have b0:Tendsto (fun b:ℝ=>b) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    have A:=actual_hot_trace
    have L:Tendsto (fun b:ℝ=>(b*total (exp (-b))-b*(3*(n:ℝ)/2))*(b^n*spacedPartition n (exp (-b))))
        (𝓝[>] 0) (𝓝 ((π/4)^(n+1))):=by
      have E:π/4*(π/4)^n=(π/4)^(n+1):=by rw [pow_succ];ring
      rw [←E]
      simpa using (A.sub (b0.mul_const (3*(n:ℝ)/2))).mul ih
    have U:Tendsto (fun b:ℝ=>(b*total (exp (-b)))*(b^n*spacedPartition n (exp (-b))))
        (𝓝[>] 0) (𝓝 ((π/4)^(n+1))):=by
      simpa [pow_succ,mul_comm] using A.mul ih
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
    · filter_upwards [self_mem_nhdsWithin] with b B
      have B':0<b:=B
      have H:=mul_le_mul_of_nonneg_left (spaced_bounds n (hot_r_pos b) (hot_r_lt B')).1 (pow_nonneg B'.le (n+1))
      convert H using 1 <;> rw [pow_succ] <;> ring
    · filter_upwards [self_mem_nhdsWithin] with b B
      have B':0<b:=B
      have H:=mul_le_mul_of_nonneg_left (spaced_bounds n (hot_r_pos b) (hot_r_lt B')).2 (pow_nonneg B'.le (n+1))
      convert H using 1 <;> rw [pow_succ] <;> ring

#print axioms spaced_split
#print axioms spaced_bounds
#print axioms hot_spaced_partition
end AdS5CFT4.Localization.SchurGas
