import AdS5CFT4.Localization.CanonicalPlanar
import AdS5CFT4.Localization.D5Dictionary

/-! # Macroscopic exterior Wilson character and the wrapped D5
The canonical limit is taken at fixed b=√λ, before b→∞. The real
variable z is log fugacity, μ=−z/b. The exact matrix ensemble and the
renormalized wrapped D5 action are evaluated independently. -/
open Real Set Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CanonicalObservable
open FermiSpectrum ExteriorWilson D5Dictionary D5Occupation D5Flux

theorem grand_reparam {b : ℝ} (hb : 0<b) (ν z : ℝ) :
    continuum (b^2/4) ν z=b*grand b ν (-z/b) := by
  let f := fun x : ℝ ↦ soft b (x-(-z/b))
  have sf : Continuous f := by unfold f soft;fun_prop (disch := intro x;positivity)
  have root : sqrt (b^2/4)=b/2 := (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by ring)
  have e (x : ℝ) : logTest (exp z) (exp (sqrt (b^2/4)*x))=b*f (x/2) := by
    unfold logTest f soft
    rw [root,←exp_add,show b*(x/2-(-z/b))=z+b/2*x by field_simp;ring]
    field_simp
  have E : target (b^2/4) (logTest (exp z))=b*angular 0 π f := by
    rw [angular_semicircle f sf]
    unfold target semicircle
    simp_rw [e,show ∀ x : ℝ,sqrt (4-x^2)*(b*f (x/2))=b*(sqrt (4-x^2)*f (x/2)) by intro x;ring]
    rw [intervalIntegral.integral_const_mul];ring
  unfold continuum grand
  change _=b*(ν*(-z/b)+angular 0 π f)
  rw [E];field_simp;ring

theorem equal_levels {b θ : ℝ} (hb : 0<b) (hθ : θ∈Set.Icc 0 π) :
    level (b^2/4) (fraction θ)=b*free b (fraction θ) := by
  let ν := fraction θ
  have B : BddBelow (Set.range (grand b ν)) := by
    refine ⟨moment θ,?_⟩;rintro _ ⟨v,rfl⟩;exact (canonical_lower hθ v).trans (grand_bounds hb ν v).1
  have eqS : ((fun x : ℝ ↦ b*x) '' Set.range (grand b ν))=Set.range (continuum (b^2/4) ν) := by
    ext x;constructor
    · rintro ⟨_,⟨μ,rfl⟩,rfl⟩;refine ⟨-b*μ,?_⟩
      rw [grand_reparam hb,show -(-b*μ)/b=μ by field_simp]
    · rintro ⟨z,rfl⟩;exact ⟨_,⟨-z/b,rfl⟩,(grand_reparam hb ν z).symm⟩
  have H := (isGLB_csInf (Set.range_nonempty _) B).mul_left hb.le
  rw [eqS] at H
  exact (isGLB_csInf (Set.range_nonempty _) ⟨_,H.1⟩).unique H

theorem matrix_model_planar {θ b : ℝ} (hb : 0<b) (hθ : θ∈Set.Icc 0 π)
    (lo : 0<fraction θ) (hi : fraction θ<1) (k : ℕ → ℕ) (hk : ∀ N,k N≤N)
    (frac : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 (fraction θ))) :
    Tendsto (fun N ↦ rate N (k N) (b^2/4)/b) atTop (𝓝 (free b (fraction θ))) := by
  have H := (fixed_filling_limit (u:=b^2/4) (by positivity) lo hi k hk frac).div_const b
  rwa [equal_levels hb hθ,mul_comm b,mul_div_cancel_right₀ _ hb.ne'] at H

/-- An ordered limit of the actual measured unnormalized character. -/
theorem matrix_to_probe {θ : ℝ} (hθ : θ∈Set.Icc 0 π) (lo : 0<fraction θ) (hi : fraction θ<1)
    (k : ℕ → ℕ) (hk : ∀ N,k N≤N) (frac : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 (fraction θ))) :
    (∀ b : ℝ,0<b → Tendsto (fun N ↦ rate N (k N) (b^2/4)/b) atTop (𝓝 (free b (fraction θ)))) ∧
      Tendsto (fun b ↦ free b (fraction θ)) atTop (𝓝 (2/(3*π)*sin θ^3)) :=
  ⟨fun _ hb ↦ matrix_model_planar hb hθ lo hi k hk frac,canonical_strong hθ⟩

#print axioms matrix_to_probe
end AdS5CFT4.Localization.CanonicalObservable
