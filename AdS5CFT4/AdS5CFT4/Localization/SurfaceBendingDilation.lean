import AdS5CFT4.Localization.SurfaceBendingPhysical
/-! Independent zero-mode radial scale y=√(1+κ²)z in the actual
previously derived normalized Hessian. Includes the coordinate Jacobian
and physical source unchanged under the radial dilation. -/
noncomputable section
open Real Matrix intervalIntegral MeasureTheory
namespace AdS5CFT4.Localization.SurfaceBending
def slope(κ:ℝ):ℝ:=sqrt (c κ)
theorem slope_pos(κ:ℝ):0<slope κ:=by unfold slope c;positivity
theorem slope_sq(κ:ℝ):(slope κ)^2=c κ:=sq_sqrt (by unfold c;positivity)
def tangentialDilation(κ:ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ):Matrix (Fin 2) (Fin 4) ℝ:=
  fun a i↦if i=2 then slope κ*P a i else P a i
theorem dot_dilation(κ:ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ):
    dotcol (tangentialDilation κ P) 0=dotcol P 0 ∧
    dotcol (tangentialDilation κ P) 1=dotcol P 1 ∧
    dotcol (tangentialDilation κ P) 2=c κ*dotcol P 2:=by
  simp [dotcol,tangentialDilation,mul_pow,slope_sq,mul_add]
theorem exact_density(κ y:ℝ)(Y:0<y)(P:Matrix (Fin 2) (Fin 4) ℝ)(H:∀a,P a 3=0):
    normalizedHess κ (y/slope κ) (tangentialDilation κ P)/slope κ=
      c κ*(dotcol P 0+dotcol P 1+dotcol P 2)/y^3:=by
  have C:0<c κ:=by unfold c;positivity
  have S:=slope_pos κ
  have J:∀a,tangentialDilation κ P a 3=0:=by intro a;simp [tangentialDilation,H]
  rw [zero_mode _ _ _ (div_pos Y S).ne' J]
  rw [(dot_dilation κ P).1,(dot_dilation κ P).2.1,(dot_dilation κ P).2.2,
    mul_div_cancel_left₀ _ C.ne']
  field_simp [Y.ne',S.ne']
  rw [←slope_sq]
theorem actual_source_derivative(κ:ℝ)(f:ℝ→ℝ)(z d:ℝ)
    (D:HasDerivAt f d (slope κ*z)):
    HasDerivAt (fun z↦f (slope κ*z)) (slope κ*d) z:=by
  convert D.comp z ((hasDerivAt_id z).const_mul (slope κ)) using 1 <;>simp [Function.comp_def] <;>ring
theorem actual_integral(κ l h:ℝ)(L:0<l)(H:0<h)
    (P:ℝ→Matrix (Fin 2) (Fin 4) ℝ)(Z:∀y a,P y a 3=0):
    (∫z in (l/slope κ)..(h/slope κ),
      normalizedHess κ z (tangentialDilation κ (P (slope κ*z))))=
      c κ*(∫y in l..h,(dotcol (P y) 0+dotcol (P y) 1+dotcol (P y) 2)/y^3):=by
  have S:=slope_pos κ
  let f:=fun y↦normalizedHess κ (y/slope κ) (tangentialDilation κ (P y))
  have E:(fun z↦normalizedHess κ z (tangentialDilation κ (P (slope κ*z))))=
      fun z↦f (slope κ*z):=by
    funext z;unfold f
    rw [mul_div_cancel_left₀ _ S.ne']
  rw [E,integral_comp_mul_left _ S.ne']
  rw [show slope κ*(l/slope κ)=l by field_simp [S.ne'],show slope κ*(h/slope κ)=h by field_simp [S.ne']]
  simp only [smul_eq_mul]
  rw [←intervalIntegral.integral_const_mul]
  calc _=(∫y in l..h,c κ*((dotcol (P y) 0+dotcol (P y) 1+dotcol (P y) 2)/y^3)):=by
          apply integral_congr;intro y Y
          have Y0:0<y:=lt_of_lt_of_le (lt_min L H) Y.1
          unfold f
          dsimp only
          rw [←div_eq_inv_mul,exact_density κ y Y0 _ (Z y)]
          ring
       _=_:=intervalIntegral.integral_const_mul _ _
#print axioms exact_density
#print axioms actual_integral
end AdS5CFT4.Localization.SurfaceBending
