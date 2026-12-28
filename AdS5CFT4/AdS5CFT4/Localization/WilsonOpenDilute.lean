import AdS5CFT4.Localization.WilsonOpenBasis
/-! True fixed-mode large-length one-loop dilute limit of the
actual Wilson open chain, including the factor of four relative
to a length-K periodic chain. No finite-coupling extrapolation
of the planar one-loop Hamiltonian. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonOpen

def gaugeScaled(m K:ℝ):ℝ:=(K*sin (π*m/(2*K))/π)^2/2

theorem sine_limit(m:ℝ):Tendsto (fun K:ℝ=>K*sin (π*m/(2*K))/π) atTop (𝓝 (m/2)):=by
  by_cases M:m=0
  · simp [M]
  · have I:Tendsto (fun K:ℝ=>π*m/(2*K)) atTop (𝓝 0):=by
      convert (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (π*m/2) using 1
      · funext K;simp only [div_eq_mul_inv,mul_inv_rev] <;>ring
      · simp
    have H:Tendsto (fun K:ℝ=>π*m/(2*K)) atTop (𝓝[≠] 0):=by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨I,?_⟩
      filter_upwards [eventually_gt_atTop (0:ℝ)] with K P
      exact div_ne_zero (mul_ne_zero pi_ne_zero M) (by positivity)
    have D:=(Real.tendsto_sin_div_nhdsNE_zero.comp H).const_mul (m/2)
    rw [mul_one] at D
    apply D.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with K P
    dsimp only [Function.comp_def]
    field_simp [P.ne',pi_ne_zero,M]
    <;>ring

theorem actual_dilute(m:ℝ):Tendsto (gaugeScaled m) atTop (𝓝 (m^2/8)):=by
  unfold gaugeScaled
  convert ((sine_limit m).pow 2).div_const 2 using 1
  ring

theorem physical_scaled{lam:ℝ}(L:lam≠0)(n:ℕ)(r:Fin (n+1)):
    ((n:ℝ)+1)^2*anomalous lam n r/lam=gaugeScaled (r.val:ℝ) ((n:ℝ)+1):=by
  unfold anomalous gaugeScaled momentum
  have A:((n:ℝ)+1)≠0:=by positivity
  have E:(r.val:ℝ)*π/((n:ℝ)+1)/2=π*(r.val:ℝ)/(2*((n:ℝ)+1)):=by
    field_simp [A] <;> ring
  rw [E]
  field_simp [L,pi_ne_zero]
  <;>ring

theorem moving_length(m:ℕ):
    Tendsto (fun n:ℕ=>gaugeScaled (m:ℝ) ((n:ℝ)+1)) atTop (𝓝 ((m:ℝ)^2/8)):=by
  exact (actual_dilute (m:ℝ)).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

#print axioms moving_length
#print axioms physical_scaled
end AdS5CFT4.Localization.WilsonOpen
