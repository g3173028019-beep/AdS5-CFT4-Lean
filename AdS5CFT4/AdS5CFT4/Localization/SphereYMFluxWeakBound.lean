import AdS5CFT4.Localization.SphereYMFluxWeakRate
/-! Exact normalization of the original subcritical coefficient upper bound.
The radius identity is kept separate from the finite-rank inequality. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.SphereYMHeat
theorem bound_normalization {r a : ℝ} (hr : 0<r) (hr' : r<1) {N : ℕ} (hN : 0<N) :
    exp (-(N:ℝ)*a/2)*((1-r)⁻¹^2*exp ((N:ℝ)*a*r/(1+r))/r^(N-1))/(N:ℝ)=
      r/((N:ℝ)*(1-r)^2)*exp (-(N:ℝ)*(a/2-a*r/(1+r)+log r)) := by
  have E : exp (-(N:ℝ)*(a/2-a*r/(1+r)+log r))=
      exp (-(N:ℝ)*a/2)*exp ((N:ℝ)*a*r/(1+r))/r^N := by
    have P : r^N=exp ((N:ℝ)*log r) := by rw [exp_natCast_mul,exp_log hr]
    rw [P,←exp_add,←exp_sub]
    congr 1;ring
  rw [E]
  have J : r^N=r^(N-1)*r := by rw [←pow_succ];congr 1;omega
  have K : r*(r^N)⁻¹=(r^(N-1))⁻¹ := by
    rw [J,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  symm
  calc _ = (r*(r^N)⁻¹)*((N:ℝ)⁻¹*((1-r)^2)⁻¹*exp (-(N:ℝ)*a/2)*exp ((N:ℝ)*a*r/(1+r))) := by
    simp only [div_eq_mul_inv,mul_inv_rev];ring
    _ = _ := by rw [K,inv_pow];ring
theorem general_weak_bound {r a : ℝ} (hr : 0<r) (hr' : r<1) (ha : 0≤a) {N : ℕ} (hN : 0<N) :
    |laguerreFlux N a|≤
      r/((N:ℝ)*(1-r)^2)*exp (-(N:ℝ)*(a/2-a*r/(1+r)+log r)) := by
  have Z : 0<(N:ℝ) := by exact_mod_cast hN
  have H := positive_laguerre_bound (mul_nonneg Z.le ha) hr hr' (N-1)
  rw [show N-1+1=N by omega] at H
  unfold laguerreFlux
  rw [abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_pos Z,show -(N:ℝ)*a = -((N:ℝ)*a) by ring]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (exp_nonneg _)) Z.le).trans
    (le_of_eq (bound_normalization hr hr' hN))
theorem actual_weak_bound {u : ℝ} (hu : 0<u) {N : ℕ} (hN : 0<N) :
    |laguerreFlux N (weakLaguerreArg u)| ≤
      weakRadius u/((N:ℝ)*(1-weakRadius u)^2)*exp (-(N:ℝ)*weakFluxRate u) := by
  have H := general_weak_bound (weak_radius_pos u) (weak_radius_lt hu)
    (show 0≤weakLaguerreArg u by unfold weakLaguerreArg;positivity) hN
  rwa [weak_rate_identity u] at H
#print axioms actual_weak_bound
end AdS5CFT4.Localization.SphereYMHeat
