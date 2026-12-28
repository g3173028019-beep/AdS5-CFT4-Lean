import AdS5CFT4.Localization.WallGeneralMoment
import AdS5CFT4.Localization.WallGeneralGlue
/-! Actual S-duality wall transform of every normal-ordered angular
directional Taylor coefficient (all k, fixed arbitrary color rank).
The physical pole-state interpretation is the localization convention;
the full span of interacting states is not assumed. -/
noncomputable section
open Complex MeasureTheory
namespace AdS5CFT4.Localization.WallGeneralSource
open WallCartan WallHyper WallGaussianPair WallObservable

theorem angular_alt{n:ℕ}(s t:ℂ)(k:ℕ)(v:C n):Alt (angleJet s k t v):=by
  intro w x
  have E:(fun u:ℂ↦packet s u v (weyl w x))=(fun u:ℂ↦eps w*packet s u v x):=
    funext (fun u↦packet_alt s u v w x)
  have J:=congrArg (fun f:ℂ→ℂ↦iteratedDeriv k f t) E
  rw [iteratedDeriv_const_mul_field,angleJet_iterated,angleJet_iterated] at J
  exact J

theorem zeroJet_integrable{n:ℕ}{s:ℂ}(S0:0<s.re)(k:ℕ)(v:C n):
    Integrable (angleJet s k 0 v):=by
  apply (jetEnv_integrable S0 k v).mono' (angleJet_cont s k 0 v).aestronglyMeasurable
  exact Filter.Eventually.of_forall (angleJet_bound S0 k (by norm_num) v)

theorem arbitrary_angular_S{n:ℕ}{s:ℂ}(S0:0<s.re)(k:ℕ)(m v:C n)(M:Function.Injective (coord m)):
    S (classFn (angleJet s k 0 v)) m=
      (Complex.I^(n.choose 2))⁻¹*z n s*(Complex.I/s)^k*classFn (angleJet s⁻¹ k 0 v) m:=by
  have J:=actual_cleared (angleJet s k 0 v) (angular_alt s 0 k v) (zeroJet_integrable S0 k v) m
  rw [all_angular_fourier S0 k m v] at J
  have R:rad m≠0:=by unfold rad;exact_mod_cast Δ_nonzero M
  have I0:Complex.I^(n.choose 2)≠0:=pow_ne_zero _ Complex.I_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero I0 R)
  rw [J]
  unfold classFn
  field_simp [R,I0] <;>ring

theorem self_dual_angular{n:ℕ}(k:ℕ)(m v:C n)(M:Function.Injective (coord m)):
    S (classFn (angleJet 1 k 0 v)) m=
      (Complex.I^(n.choose 2))⁻¹*Complex.I^k*classFn (angleJet 1 k 0 v) m:=by
  rw [arbitrary_angular_S (by norm_num:0<(1:ℂ).re) k m v M]
  simp [z]
#print axioms arbitrary_angular_S
#print axioms self_dual_angular
end AdS5CFT4.Localization.WallGeneralSource
