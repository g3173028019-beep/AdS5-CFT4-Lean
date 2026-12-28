import AdS5CFT4.Gauge.TensorHorizonCoefficientGrowth
import Mathlib.Analysis.SpecificLimits.Normed
/-! Positive local convergence radius for the actual formal tower.
A quadratic coefficient bound divided by the nonvanishing quadratic
indicial factor yields a uniform finite prefix amplification.
Strong induction gives exponential coefficient control, and the
genuine geometric majorant yields absolute convergence. It does not
assert global boundary pole/zero continuation. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Real Complex PowerSeries
open scoped PowerSeries
theorem prefix_geometric {a:ℕ→ℂ} {N:ℕ} {S:ℝ} (s:1≤S)
    (E:∀m≥N,∀M:ℝ,0≤M→(∀r≤m,‖a r‖≤M)→‖a (m+1)‖≤S*M):
    ∃D:ℝ,0<D ∧ ∀m:ℕ,‖a m‖≤D*S^m:=by
  let D:ℝ:=1+∑j∈Finset.range (N+1),‖a j‖
  have p:0<D:=by unfold D;positivity
  refine ⟨D,p,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m IH =>
    by_cases h:m≤N
    · have A:‖a m‖≤∑j∈Finset.range (N+1),‖a j‖:=Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_range.mpr (by omega))
      have B:‖a m‖≤D:=by unfold D;linarith
      have S0:1≤S^m:=one_le_pow₀ s
      exact B.trans (by nlinarith [mul_nonneg p.le (sub_nonneg.mpr S0)])
    · cases m with
      | zero=>omega
      | succ m =>
        have n:N≤m:=by omega
        have H:∀r≤m,‖a r‖≤D*S^m:=by
          intro r hr;apply (IH r (by omega)).trans
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s hr) p.le
        have V:=E m n (D*S^m) (by positivity [show 0≤S by linarith]) H
        rw [pow_succ];convert V using 1 <;>ring
theorem series_exponential {n:ℕ} (κ:ℂ) (Y:ℂ⟦X⟧) (E:residual (-(2:ℂ)*(n:ℂ)) κ Y=0):
    ∃D S:ℝ,0<D ∧ 1≤S ∧ ∀m:ℕ,‖coeff m Y‖≤D*S^m:=by
  let S:=2*lowSize (-(2:ℂ)*(n:ℂ)) κ
  have s:1≤S:=by unfold S lowSize;linarith [norm_nonneg (-(2:ℂ)*(n:ℂ)),norm_nonneg κ]
  obtain ⟨D,p,A⟩:=prefix_geometric (a:=fun r=>coeff r Y) (N:=2*n) s
    (fun m hm M p H=>tail_coefficient_bound n κ E hm p H)
  exact ⟨D,S,p,s,A⟩
theorem formal_positive_radius {n:ℕ} (κ:ℂ) (Y:ℂ⟦X⟧) (E:residual (-(2:ℂ)*(n:ℂ)) κ Y=0):
    ∃r:ℝ,0<r ∧ ∀z:ℂ,‖z‖<r→Summable (fun m:ℕ=>‖coeff m Y*z^m‖):=by
  obtain ⟨D,S,p,s,H⟩:=series_exponential κ Y E
  have sp:0<S:=zero_lt_one.trans_le s
  refine ⟨1/S,by positivity,?_⟩
  intro z hz
  have b:0≤S*‖z‖:=mul_nonneg sp.le (norm_nonneg _)
  have b1:S*‖z‖<1:=by
    have P:‖z‖*S<1:=(lt_div_iff₀ sp).mp hz
    linarith
  have G:Summable (fun m:ℕ=>(S*‖z‖)^m):=summable_geometric_of_lt_one b b1
  apply Summable.of_nonneg_of_le (fun m=>norm_nonneg _) (fun m=>?_) (G.mul_left D)
  rw [norm_mul,norm_pow]
  calc _≤D*S^m*‖z‖^m:=mul_le_mul_of_nonneg_right (H m) (pow_nonneg (norm_nonneg _) _)
    _=D*(S*‖z‖)^m:=by rw [mul_pow];ring
#print axioms series_exponential
#print axioms formal_positive_radius
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

