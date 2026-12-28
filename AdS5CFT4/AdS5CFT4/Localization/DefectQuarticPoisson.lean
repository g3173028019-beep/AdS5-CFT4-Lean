import AdS5CFT4.Localization.DefectQuarticCauchy
import AdS5CFT4.Localization.DefectQuarticLegs
/-! # The actual massless Poisson leg and its conformal infinity
Verify the genuine second x,z derivatives of the preceding K and
the source-normalizing real-line integral, hence the massless
AdS₂ E-L equation (the conformal metric supplies z²). The fourth
leg is also the literal pointwise weight-rescaled limit a²K_a
as a→∞, as appropriate for the compactified boundary line.
This is not a coincident-source shortcut or a global finite-point
to infinity limit of all quantum diagrams.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticPoisson
open DefectQuarticLegs
open DefectQuarticCauchy (k1 k1_integral k1_integrable)

theorem dxx_jet {z:ℝ}(Z:0<z)(a x:ℝ):
    HasDerivAt (dx a z) (-2*z/(den a z x)^2+8*z*(x-a)^2/(den a z x)^3) x:=by
  have D:HasDerivAt (den a z) (2*(x-a)) x:=by
    convert (((hasDerivAt_id x).sub_const a).pow 2).const_add (z^2) using 1
    · funext t;unfold den;simp only [Pi.pow_apply,id_eq] <;>ring
    · simp
  unfold dx
  apply (((hasDerivAt_id x).sub_const a |>.const_mul (-2*z)).fun_div (D.pow 2) (pow_ne_zero 2 (den_pos Z a x).ne')).congr_deriv
  simp only [Pi.pow_apply,id_eq]
  field_simp [(den_pos Z a x).ne'] <;>ring

theorem dzz_jet {z:ℝ}(Z:0<z)(a x:ℝ):
    HasDerivAt (fun w ↦dz a w x) (-2*z/(den a z x)^2-4*z*((x-a)^2-z^2)/(den a z x)^3) z:=by
  have D:HasDerivAt (fun w ↦den a w x) (2*z) z:=by
    simpa [den] using ((hasDerivAt_id z).pow 2).add_const ((x-a)^2)
  unfold dz
  apply ((((hasDerivAt_id z).pow 2).const_sub ((x-a)^2)).fun_div (D.pow 2) (pow_ne_zero 2 (den_pos Z a x).ne')).congr_deriv
  simp only [Pi.pow_apply,id_eq]
  field_simp [(den_pos Z a x).ne'] <;>ring

theorem harmonic {z:ℝ}(Z:0<z)(a x:ℝ):
    deriv (deriv (K a z)) x+deriv (fun w ↦deriv (fun v ↦K a v x) w) z=0:=by
  have E:deriv (K a z)=dx a z:=funext (fun t ↦(actual_dx Z a t).deriv)
  have F:(fun w ↦deriv (fun v ↦K a v x) w)=ᶠ[𝓝 z](fun w ↦dz a w x):=by
    filter_upwards [lt_mem_nhds Z] with w W
    exact (actual_dz W a x).deriv
  rw [E,F.deriv_eq,(dxx_jet Z a x).deriv,(dzz_jet Z a x).deriv]
  field_simp [(den_pos Z a x).ne'];unfold den;ring

theorem source_mass {z:ℝ}(Z:0<z)(a:ℝ):(∫x:ℝ,K a z x/π)=1:=by
  have H:(fun x:ℝ ↦K a z x/π)=(fun x ↦z/π*k1 z (x-a)):=by
    funext x;unfold K den k1 DefectQuarticCauchy.den;ring
  rw [H,integral_const_mul,integral_sub_right_eq_self,k1_integral Z]
  field_simp [Z.ne',pi_ne_zero]

theorem infinity_leg(z x:ℝ):Tendsto (fun a:ℝ ↦a^2*K a z x) atTop (𝓝 z):=by
  have H:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have D:Tendsto (fun a:ℝ ↦z^2*(a⁻¹)^2+(x*a⁻¹-1)^2) atTop (𝓝 1):=by
    simpa using ((H.pow 2).const_mul (z^2)).add (((H.const_mul x).sub_const 1).pow 2)
  have T:Tendsto (fun a:ℝ ↦z/(z^2*(a⁻¹)^2+(x*a⁻¹-1)^2)) atTop (𝓝 z):=by
    convert (tendsto_const_nhds (x:=z)).div D one_ne_zero using 1 <;>simp
  apply T.congr'
  filter_upwards [eventually_gt_atTop (max 1 x)] with a A
  have P:0<a:=lt_trans zero_lt_one ((le_max_left _ _).trans_lt A)
  have N:0<den a z x:=by
    unfold den
    have H:x-a<0:=sub_neg.mpr ((le_max_right _ _).trans_lt A)
    exact add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_ne_zero H.ne)
  have J:z^2*(a⁻¹)^2+(x*a⁻¹-1)^2=den a z x/a^2:=by unfold den;field_simp [P.ne'] <;>ring
  rw [J]
  unfold K
  field_simp [N.ne',P.ne'] <;>ring

#print axioms harmonic
#print axioms source_mass
#print axioms infinity_leg
end AdS5CFT4.Localization.DefectQuarticPoisson
