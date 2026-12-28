import AdS5CFT4.Localization.OneBoxWeakBounds
/-! A genuine real integration-by-parts relation makes the weak-scale
coefficient depend only on the relative eigenvalue gap, rather than
on a separate unfixed center contribution. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

def Aweight(n:ℕ)(x:ℝ):ℝ:=profile x^n*profile1 x^2
def Bweight(n:ℕ)(x:ℝ):ℝ:=profile x^(n+1)*profile2 x

theorem profile_pow_bound(n:ℕ)(x:ℝ):0≤profile x^n ∧ profile x^n≤1:=
  ⟨pow_nonneg (profile_nonneg x) _,pow_le_one₀ (profile_nonneg x) (profile_le_one x)⟩

theorem A_bound(n:ℕ)(x:ℝ):|Aweight n x|≤4*(1+x^2)⁻¹:=by
  have P:=profile_pow_bound n x
  have D:=profile1_bound x
  have U:=profile1_uniform x
  unfold Aweight
  rw [abs_mul,abs_of_nonneg P.1,abs_of_nonneg (sq_nonneg _),←sq_abs (profile1 x)]
  refine (mul_le_of_le_one_left (sq_nonneg _) P.2).trans ?_
  nlinarith [mul_le_mul D U (abs_nonneg _) (by positivity : 0≤2*(1+x^2)⁻¹)]

theorem B_bound(n:ℕ)(x:ℝ):|Bweight n x|≤8*(1+x^2)⁻¹:=by
  have P:=profile_pow_bound (n+1) x
  unfold Bweight
  rw [abs_mul,abs_of_nonneg P.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) P.2).trans (profile2_bound x)

theorem A_integrable(n:ℕ):Integrable (Aweight n):=by
  have C:Continuous (Aweight n):=by
    unfold Aweight
    exact (profile_continuous.pow n).mul ((show Continuous profile1 from
      continuous_iff_continuousAt.mpr (fun x↦(profile_d2 x).continuousAt)).pow 2)
  exact (integrable_inv_one_add_sq.const_mul 4).mono' C.aestronglyMeasurable
    (Eventually.of_forall fun x↦by simpa [Real.norm_eq_abs] using A_bound n x)

theorem B_integrable(n:ℕ):Integrable (Bweight n):=by
  have C:Continuous profile2:=by
    unfold profile2
    exact (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).div
      ((continuous_const.add (continuous_id.pow 2)).pow 3)
      (fun x↦by change ((1:ℝ)+x^2)^3≠0;positivity)
  exact (integrable_inv_one_add_sq.const_mul 8).mono' ((profile_continuous.pow (n+1)).mul C).aestronglyMeasurable
    (Eventually.of_forall fun x↦by simpa [Real.norm_eq_abs] using B_bound n x)

def boundary(n:ℕ)(x:ℝ):ℝ:=profile x^(n+1)*profile1 x

theorem boundary_d(n:ℕ)(x:ℝ):HasDerivAt (boundary n) ((n+1:ℝ)*Aweight n x+Bweight n x) x:=by
  have H:=((profile_d1 x).pow (n+1)).mul (profile_d2 x)
  change HasDerivAt (fun y:ℝ↦profile y^(n+1)*profile1 y) _ x
  apply H.congr_deriv
  unfold Aweight Bweight
  simp
  ring

theorem boundary_bound(n:ℕ)(x:ℝ):‖boundary n x‖≤2*(1+x^2)⁻¹:=by
  unfold boundary
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (profile_pow_bound (n+1) x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (profile_pow_bound (n+1) x).2).trans (profile1_bound x)

theorem boundary_decay(n:ℕ){l:Filter ℝ}(L:Tendsto (fun x:ℝ↦|x|) l atTop):
    Tendsto (boundary n) l (𝓝 0):=by
  have A:=tendsto_pow_atTop (α:=ℝ) (by decide:(2:ℕ)≠0)
  have B:=tendsto_atTop_add_const_left _ 1 (A.comp L)
  have C:= (tendsto_inv_atTop_zero.comp B).const_mul (2:ℝ)
  apply squeeze_zero_norm' (Eventually.of_forall (boundary_bound n))
  simpa [Function.comp_def,sq_abs] using C

theorem actual_IBP(n:ℕ):
    (∫x:ℝ,Bweight n x)=-(n+1:ℝ)*(∫x:ℝ,Aweight n x):=by
  have H:=integral_of_hasDerivAt_of_tendsto (boundary_d n)
    (((A_integrable n).const_mul (n+1:ℝ)).add (B_integrable n))
    (boundary_decay n tendsto_abs_atBot_atTop) (boundary_decay n tendsto_abs_atTop_atTop)
  rw [integral_add ((A_integrable n).const_mul _) (B_integrable n),integral_const_mul] at H
  linarith

#print axioms actual_IBP
end AdS5CFT4.Localization.OneBox
