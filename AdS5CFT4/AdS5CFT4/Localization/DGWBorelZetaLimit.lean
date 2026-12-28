import AdS5CFT4.Localization.MassKernel
import Mathlib.Analysis.Normed.Group.Tannery
/-! The actual Matsubara factor tends to one at large perturbative order.
True domination includes all modes and is independent of the rank. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.MassKernel

theorem matsubara_large_order:
    Tendsto (fun k:ℕ↦moment (2*(k+1)+1)) atTop (𝓝 1):=by
  have H(j:ℕ):Tendsto (fun k:ℕ↦1/(p j)^(2*(k+1)+1)) atTop
      (𝓝 (if j=0 then (1:ℝ) else 0)):=by
    by_cases J:j=0
    · subst j;simp [p]
    · have L:1<p j:=by
        unfold p
        have X:(0:ℝ)<j:=by exact_mod_cast Nat.pos_of_ne_zero J
        linarith
      have A:0≤(p j)⁻¹:=by positivity
      have B:(p j)⁻¹<1:=inv_lt_one_of_one_lt₀ L
      have R:Tendsto (fun k:ℕ↦2*(k+1)+1) atTop atTop:=tendsto_atTop_mono (fun k↦by change k≤2*(k+1)+1;omega) tendsto_id
      simpa [J,one_div,inv_pow,Function.comp_def] using (tendsto_pow_atTop_nhds_zero_of_lt_one A B).comp R
  have D:=tendsto_tsum_of_dominated_convergence (sum_moment (by decide:1<3)) H ?_
  · unfold moment
    rw [tsum_eq_single 0] at D
    · simpa using D
    · intro j J;simp [J]
  · filter_upwards with k j
    have P:1≤p j:=by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_right₀ P (by omega)
#print axioms matsubara_large_order
end AdS5CFT4.Localization.MassKernel
