import AdS5CFT4.Localization.MatrixLoop
/-! # True Stieltjes resolvent kernels away from the real spectrum
The complex test R_z(x)=1/(z−x) is defined for every Im z≠0.
It is bounded with a bounded actual derivative, and the two-coordinate
divided difference is a product identity valid even at collision. -/
open Complex Real MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.Resolvent

def R(z:ℂ)(x:ℝ):ℂ:=(z-(x:ℂ))⁻¹

theorem denom_ne{z:ℂ}(H:z.im≠0)(x:ℝ):z-(x:ℂ)≠0:=by
  intro E
  have A:=congrArg Complex.im E
  simpa using H (by simpa using A)

theorem denom_bound(z:ℂ)(x:ℝ):|z.im|≤‖z-(x:ℂ)‖:=by
  simpa using Complex.abs_im_le_norm (z-(x:ℂ))

theorem R_bound{z:ℂ}(H:z.im≠0)(x:ℝ):‖R z x‖≤|z.im|⁻¹:=by
  rw [R,norm_inv]
  exact inv_anti₀ (abs_pos.mpr H) (denom_bound z x)

theorem R_derivative{z:ℂ}(H:z.im≠0)(x:ℝ):
    HasDerivAt (R z) ((R z x)^2) x:=by
  have A:= (hasDerivAt_id' (x:ℂ)).const_sub z
  have B:=(A.inv (denom_ne H x)).comp_ofReal
  unfold R
  simpa [one_div,inv_pow] using B

theorem R_continuous{z:ℂ}(H:z.im≠0):Continuous (R z):=
  continuous_iff_continuousAt.mpr (fun x↦(R_derivative H x).continuousAt)

theorem R_diff{z:ℂ}(H:z.im≠0)(x y:ℝ):R z y-R z x=((y-x:ℝ):ℂ)*R z x*R z y:=by
  unfold R
  push_cast
  field_simp [denom_ne H x,denom_ne H y]
  ring

theorem R_times{z:ℂ}(H:z.im≠0)(x:ℝ):(x:ℂ)*R z x=z*R z x-1:=by
  unfold R
  field_simp [denom_ne H x]
  ring

theorem R_im{z:ℂ}(H:0<z.im)(x:ℝ):(R z x).im<0:=by
  rw [R,Complex.inv_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos H) (Complex.normSq_pos.mpr (denom_ne H.ne' x))

#print axioms R_derivative
#print axioms R_diff
#print axioms R_bound
end AdS5CFT4.Localization.Resolvent
