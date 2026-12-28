import AdS5CFT4.Localization.OneBoxIntegral
/-! True continuous extension through every collision stratum.
A local uniform Lorentzian envelope gives dominated convergence in
the Cartan variables; the apparent Nekrasov denominator singularities
are removable for the complete real colour Hessian. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

theorem shifted_lorentz_bound(b x M:ℝ)(B:|b|≤M):
    (1+(x-b)^2)⁻¹≤2*(1+M^2)*(1+x^2)⁻¹:=by
  have C:0≤M:=(abs_nonneg b).trans B
  have D:b^2≤M^2:=by
    rw [←sq_abs b]
    nlinarith [mul_nonneg (sub_nonneg.mpr B) (add_nonneg C (abs_nonneg b))]
  have E:1+x^2≤2*(1+M^2)*(1+(x-b)^2):=by
    nlinarith [sq_nonneg (x-2*b),mul_nonneg (sq_nonneg M) (sq_nonneg (x-b))]
  rw [←one_div (1+(x-b)^2),←div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity : 0<1+(x-b)^2) (by positivity : 0<1+x^2)).mpr (by nlinarith [E])

theorem cartan_continuous{N:ℕ}(x:ℝ):
    Continuous (fun a:Fin N→ℝ↦positiveKernel a x):=by
  unfold positiveKernel
  exact continuous_const.sub (continuous_finsetProd univ (fun i _↦
    profile_continuous.comp (show Continuous (fun a:Fin N→ℝ↦x-a i) by fun_prop)))

theorem regular_continuous{N:ℕ}:Continuous (regularHessian (N:=N)):=by
  have H:Continuous (fun a:Fin N→ℝ↦∫x:ℝ,positiveKernel a x):=by
    apply continuous_iff_continuousAt.mpr
    intro a
    let M:ℝ:=‖a‖+1
    have U:∀ᶠb:Fin N→ℝ in 𝓝 a,∀i:Fin N,|b i|≤M:=by
      have T:∀ᶠb:Fin N→ℝ in 𝓝 a,‖b‖<M:=
        (continuous_norm.tendsto a).eventually_lt_const (by dsimp [M];linarith)
      exact T.mono (fun b B i↦(norm_le_pi_norm b i).trans B.le)
    apply continuousAt_of_dominated (bound:=fun x:ℝ↦(N:ℝ)*(2*(1+M^2))*(1+x^2)⁻¹)
    · exact Eventually.of_forall fun b↦(kernel_continuous b).aestronglyMeasurable
    · filter_upwards [U] with b B
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg b x)]
      refine (kernel_bound b x).trans ?_
      calc
        (∑i:Fin N,(1+(x-b i)^2)⁻¹)≤∑_i:Fin N,2*(1+M^2)*(1+x^2)⁻¹:=
          sum_le_sum (fun i _↦shifted_lorentz_bound (b i) x M (B i))
        _=_:=by simp;ring
    · exact integrable_inv_one_add_sq.const_mul _
    · exact Eventually.of_forall fun x↦(cartan_continuous x).continuousAt
  exact continuous_const.mul H

#print axioms regular_continuous
end AdS5CFT4.Localization.OneBox
