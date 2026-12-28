import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Actual Chebyshev cut sampling used in the authors'
finite-coupling QSC notebook. Every point in [-1,1],
including endpoints, admits a sequence of samples at
distance ≤π/(N+1), without any uniform-grid fiction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Real Filter Set
open scoped Topology

def cutNode(n:ℕ)(j:Fin (n+1)):ℝ:=
  cos (π*((j:ℝ)+1/2)/((n:ℝ)+1))

theorem cutNode_mem(n:ℕ)(j:Fin (n+1)):cutNode n j∈Icc (-1:ℝ) 1:=
  ⟨neg_one_le_cos _,cos_le_one _⟩

theorem cutNode_near(n:ℕ)(s:ℝ)(S:s∈Icc (-1:ℝ) 1):
    ∃j:Fin (n+1),|cutNode n j-s|≤π/((n:ℝ)+1):=by
  let θ:=arccos s
  have θ0:0≤θ:=arccos_nonneg s
  have θπ:θ≤π:=arccos_le_pi s
  let N:ℝ:=(n:ℝ)+1
  have N0:0<N:=by unfold N;positivity
  let r:=N*θ/π
  have R0:0≤r:=div_nonneg (mul_nonneg N0.le θ0) pi_pos.le
  have RN:r≤N:=by
    apply (div_le_iff₀ pi_pos).mpr
    exact mul_le_mul_of_nonneg_left θπ N0.le
  let k:=min n ⌊r⌋₊
  have K:k≤n:=min_le_left _ _
  have K0:(k:ℝ)≤r:=le_trans (by exact_mod_cast (min_le_right n ⌊r⌋₊)) (Nat.floor_le R0)
  have K1:r≤(k:ℝ)+1:=by
    by_cases H:n≤⌊r⌋₊
    · rw [show k=n from min_eq_left H]
      exact RN
    · rw [show k=⌊r⌋₊ from min_eq_right (by omega)]
      exact (Nat.lt_floor_add_one r).le
  let j:Fin (n+1):=⟨k,by omega⟩
  refine ⟨j,?_⟩
  have C:cos θ=s:=cos_arccos S.1 S.2
  have P:|((k:ℝ)+1/2)-r|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have A:π*((k:ℝ)+1/2)/N-θ=π/N*(((k:ℝ)+1/2)-r):=by
    unfold r
    field_simp [N0.ne',pi_pos.ne']
  calc
    |cutNode n j-s|=|cos (π*((k:ℝ)+1/2)/N)-cos θ|:=by rw [C];rfl
    _≤|π*((k:ℝ)+1/2)/N-θ|:=abs_cos_sub_cos_le _ _
    _=π/N*|((k:ℝ)+1/2)-r|:=by rw [A,abs_mul,abs_of_pos (div_pos pi_pos N0)]
    _≤π/N:=by simpa using mul_le_mul_of_nonneg_left P (div_nonneg pi_pos.le N0.le)

theorem cutNode_sequence(s:ℝ)(S:s∈Icc (-1:ℝ) 1):
    ∃j:∀n:ℕ,Fin (n+1),Tendsto (fun n=>cutNode n (j n)) atTop (𝓝 s):=by
  choose j J using (fun n=>cutNode_near n s S)
  refine ⟨j,?_⟩
  have A:Tendsto (fun n:ℕ=>π/((n:ℝ)+1)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul π
  have H:Tendsto (fun n=>|cutNode n (j n)-s|) atTop (𝓝 0):=squeeze_zero (fun _=>abs_nonneg _) J A
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.dist_eq] using H)

#print axioms cutNode_near
#print axioms cutNode_sequence
end AdS5CFT4.Perturbative.QSC.MixedQ
