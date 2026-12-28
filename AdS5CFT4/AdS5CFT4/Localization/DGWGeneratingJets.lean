import AdS5CFT4.Localization.DGWGeneratingAlgebra
/-! # Actual partial derivatives of the closed generating numerator
Derive every polynomial jet from the literal real functions, not
merely assign names to algebraic expressions. -/
noncomputable section
open Polynomial Real
namespace AdS5CFT4.Localization.DGWGeneratingAlgebra

theorem A_D(z:ℝ):HasDerivAt A (-1) z:=by
  change HasDerivAt (fun x:ℝ↦1-x) (-1) z
  exact (hasDerivAt_id' z).const_sub 1
theorem D_t(t z:ℝ):HasDerivAt (fun u↦D u z) (Dt t z) t:=by
  have I:=hasDerivAt_id' t
  have E:=(((I.add_const 1).pow 2).fun_sub (((I.sub_const 1).pow 2).mul_const z))
  apply E.congr_deriv
  unfold Dt;ring
theorem Dt_t(t z:ℝ):HasDerivAt (fun u↦Dt u z) (Dtt z) t:=by
  have I:=hasDerivAt_id' t
  have E:=((I.add_const 1).const_mul 2).fun_sub (((I.sub_const 1).const_mul 2).mul_const z)
  apply E.congr_deriv
  unfold Dtt;ring
theorem D_z(t z:ℝ):HasDerivAt (D t) (Dz t) z:=by
  change HasDerivAt (fun x:ℝ↦(t+1)^2-(t-1)^2*x) (-(t-1)^2) z
  simpa only [mul_one] using (((hasDerivAt_id' z).const_mul ((t-1)^2)).const_sub ((t+1)^2))

private def ap:ℝ[X]:=C 3*X^5-C 4*X^4-C 14*X^3-C 4*X^2+C 3*X
private def bp:ℝ[X]:=C 3*X^5+C 4*X^4-C 14*X^3+C 4*X^2+C 3*X
private theorem ae(t:ℝ):ap.eval t=a t:=by simp [ap,a]
private theorem be(t:ℝ):bp.eval t=b t:=by simp [bp,b]
private theorem a1e(t:ℝ):ap.derivative.eval t=a1 t:=by simp [ap,a1,derivative_mul,derivative_pow];ring
private theorem b1e(t:ℝ):bp.derivative.eval t=b1 t:=by simp [bp,b1,derivative_mul,derivative_pow];ring
private theorem a2e(t:ℝ):ap.derivative.derivative.eval t=a2 t:=by
  simp [ap,a2,derivative_mul,derivative_pow];ring
private theorem b2e(t:ℝ):bp.derivative.derivative.eval t=b2 t:=by
  simp [bp,b2,derivative_mul,derivative_pow];ring
theorem a_D(t:ℝ):HasDerivAt a (a1 t) t:=by
  rw [show a=(fun x↦ap.eval x) from (funext ae).symm,←a1e]
  exact ap.hasDerivAt t
theorem b_D(t:ℝ):HasDerivAt b (b1 t) t:=by
  rw [show b=(fun x↦bp.eval x) from (funext be).symm,←b1e]
  exact bp.hasDerivAt t
theorem a1_D(t:ℝ):HasDerivAt a1 (a2 t) t:=by
  rw [show a1=(fun x↦ap.derivative.eval x) from (funext a1e).symm,←a2e]
  exact ap.derivative.hasDerivAt t
theorem b1_D(t:ℝ):HasDerivAt b1 (b2 t) t:=by
  rw [show b1=(fun x↦bp.derivative.eval x) from (funext b1e).symm,←b2e]
  exact bp.derivative.hasDerivAt t
theorem P_t(t z:ℝ):HasDerivAt (fun u↦P u z) (Pt t z) t:=by
  exact ((a_D t).const_mul (z^2)).fun_sub ((b_D t).const_mul (z^3))
theorem Pt_t(t z:ℝ):HasDerivAt (fun u↦Pt u z) (Ptt t z) t:=by
  exact ((a1_D t).const_mul (z^2)).fun_sub ((b1_D t).const_mul (z^3))
theorem P_z(t z:ℝ):HasDerivAt (P t) (Pz t z) z:=by
  have I:=hasDerivAt_id' z
  have E:=(((I.pow 2).mul_const (a t)).fun_sub ((I.pow 3).mul_const (b t)))
  apply E.congr_deriv
  unfold Pz;ring
theorem Pz_z(t z:ℝ):HasDerivAt (Pz t) (Pzz t z) z:=by
  have I:=hasDerivAt_id' z
  have E:=(((I.const_mul 2).mul_const (a t)).fun_sub (((I.pow 2).const_mul 3).mul_const (b t)))
  apply E.congr_deriv
  unfold Pzz;ring
#print axioms P_t
#print axioms Pt_t
#print axioms P_z
#print axioms Pz_z
end AdS5CFT4.Localization.DGWGeneratingAlgebra
