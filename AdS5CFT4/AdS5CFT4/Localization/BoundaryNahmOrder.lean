import AdS5CFT4.Localization.BoundaryNeumannPlanar
/-! The principal Nahm pole identified with the S-dual Neumann
condition at θ=0 is a physical input. Its fixed-original-lambda
large-rank regime has a varying dual 't Hooft parameter of order N².
It is not legitimate to substitute this varying parameter into a
pointwise fixed-lambda planar limit; here use the exact finite-rank
integral and its uniform explicit Barnes bound instead. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BoundaryNeumann
def principalF (n:ℕ)(lam:ℝ):ℝ:=boundaryF n (dualWidth (tWidth n lam))
def coefficient(lam:ℝ):ℝ:=-(π^2)/(3*lam)
theorem dual_scaled {n:ℕ}(N:0<n){lam:ℝ}(L:0<lam):
    principalF n lam/(n:ℝ)^4=
      coefficient lam*(1-(n:ℝ)⁻¹^2)-log (16*π^2/lam)*(n:ℝ)⁻¹^2/4-
      (log n/(n:ℝ))*(n:ℝ)⁻¹/2+log (2*π)*(n:ℝ)⁻¹^3/4-
      ((log (normProduct n)-(n:ℝ)^2/2*log n)/(n:ℝ)^2)*(n:ℝ)⁻¹^2/2:=by
  have H:=widthCoupling N L
  have Q:0<dualWidth (tWidth n lam):=by unfold dualWidth;positivity [H.1]
  have P:0<(n:ℝ):=by exact_mod_cast N
  unfold principalF coefficient
  rw [boundary_exact n Q,dualCoupling H.1,H.2]
  have C:16*π^2/(lam/n)=(16*π^2/lam)*n:=by field_simp
  rw [C,log_mul (by positivity) P.ne']
  field_simp [P.ne',L.ne'] <;> ring
theorem principal_limit {lam:ℝ}(L:0<lam):
    Tendsto (fun n:ℕ↦principalF n lam/(n:ℝ)^4) atTop (𝓝 (coefficient lam)):=by
  have I:Tendsto (fun n:ℕ↦(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have J:Tendsto (fun n:ℕ↦log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have A:=((tendsto_const_nhds (x:=(1:ℝ))).sub (I.pow 2)).const_mul (coefficient lam)
  have B:=((I.pow 2).const_mul (log (16*π^2/lam))).div_const 4
  have C:=(J.mul I).div_const 2
  have D:=((I.pow 3).const_mul (log (2*π))).div_const 4
  have E:=(Barnes_limit.mul (I.pow 2)).div_const 2
  have Y:=(((A.sub B).sub C).add D).sub E
  have Z:Tendsto (fun n:ℕ↦coefficient lam*(1-(n:ℝ)⁻¹^2)-log (16*π^2/lam)*(n:ℝ)⁻¹^2/4-
      (log n/(n:ℝ))*(n:ℝ)⁻¹/2+log (2*π)*(n:ℝ)⁻¹^3/4-
      ((log (normProduct n)-(n:ℝ)^2/2*log n)/(n:ℝ)^2)*(n:ℝ)⁻¹^2/2)
      atTop (𝓝 (coefficient lam)):=by simpa only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        sub_zero,zero_mul,mul_zero,div_zero,zero_div,add_zero,mul_one] using Y
  refine Z.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n N
  exact (dual_scaled (by omega) L).symm
#print axioms principal_limit
end AdS5CFT4.Localization.BoundaryNeumann
