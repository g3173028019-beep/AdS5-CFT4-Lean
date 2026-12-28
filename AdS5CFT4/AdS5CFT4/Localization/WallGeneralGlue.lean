import AdS5CFT4.Localization.WallGeneralSource
/-! Genuine S-wall gluing of arbitrary normal-ordered finite Weyl
source on the physical traceless Cartan. -/
noncomputable section
open Complex MeasureTheory
open scoped FourierTransform
namespace AdS5CFT4.Localization.WallGeneralSource
open WallCartan WallHyper WallGaussianPair WallObservable WallGlue

theorem actual_cleared{n:ℕ}(f:C n→ℂ)(F:Alt f)(L:Integrable f)(m:C n):
    Complex.I^(n.choose 2)*rad m*S (classFn f) m=(∫x:C n,chi x m*f x):=by
  have E:(∫x:C n,Complex.I^(n.choose 2)*rad m*(WallQuiver.Z n (coord m) (coord x)*(rad x)^2*classFn f x))=
      ∫x:C n,kernel m x*f x:=
    integral_congr_ae (Filter.Eventually.of_forall (fun x↦WallObservable.point m x f))
  have J:Complex.I^(n.choose 2)*rad m*S (classFn f) m=reduced f m:=by
    unfold S reduced
    rw [mul_div_assoc',←integral_const_mul,E]
  rw [J,integral_l1 _ L F,←WallCartan.fourier]

theorem actual_wall{n:ℕ}{s:ℂ}(S0:0<s.re)(t:ℝ)(v m:C n)(M:Function.Injective (coord m)):
    S (classFn (packet s (t:ℂ) v)) m=(Complex.I^(n.choose 2))⁻¹*z n s*classFn (packet s⁻¹ (Complex.I*(t:ℂ)/s) v) m:=by
  have J:=actual_cleared (packet s (t:ℂ) v) (packet_alt s _ v) (source_integrable S0 t v) m
  rw [actual_fourier S0 t v m] at J
  have R:rad m≠0:=by unfold rad;exact_mod_cast Δ_nonzero M
  have I0:Complex.I^(n.choose 2)≠0:=pow_ne_zero _ Complex.I_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero I0 R)
  rw [J]
  unfold classFn
  field_simp [R,I0]
#print axioms actual_wall
end AdS5CFT4.Localization.WallGeneralSource
