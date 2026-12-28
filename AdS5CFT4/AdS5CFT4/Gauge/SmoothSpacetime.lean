import AdS5CFT4.Gauge.Noether
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.Subalgebra

/-! # Continuum four-coordinate model

The coefficient ring is precisely smooth complex functions of four real
coordinates. Coordinate derivatives are the actual real Fréchet derivative
on the constant coordinate frame. This uses the smooth-function algebra
construction also appearing for the *ambient*, quaternionic chart of 4/3
(S3SmoothFrame); its sphere, frame commutator and Haar integration do not apply
here. In this file the domain is R⁴, with no periodicity or asymptotic hypothesis. -/
namespace AdS5CFT4.Gauge
noncomputable section
open scoped ContDiff Matrix

abbrev Point := Space → ℝ

def smoothAlgebra : StarSubalgebra ℂ (Point → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' z := by change ContDiff ℝ ∞ (fun _ : Point => z); exact contDiff_const
  add_mem' {f g} hf hg := by change ContDiff ℝ ∞ (fun x => f x + g x); exact ContDiff.add (f := f) (g := g) hf hg
  mul_mem' {f g} hf hg := by change ContDiff ℝ ∞ (fun x => f x * g x); exact ContDiff.mul (f := f) (g := g) hf hg
  zero_mem' := by change ContDiff ℝ ∞ (fun _ : Point => (0:ℂ)); exact contDiff_const
  one_mem' := by change ContDiff ℝ ∞ (fun _ : Point => (1:ℂ)); exact contDiff_const
  star_mem' {f} hf := by
    change ContDiff ℝ ∞ (fun x => Complex.conjCLE (f x)); exact Complex.conjCLE.contDiff.comp hf

abbrev Smooth := smoothAlgebra
def direction (μ : Space) : Point := Pi.single μ 1
def directional (μ : Space) (f : Point → ℂ) (x : Point) := fderiv ℝ f x (direction μ)

theorem directional_smooth (μ : Space) (f : Smooth) : ContDiff ℝ ∞ (directional μ f.val) :=
  ((show ContDiff ℝ ∞ f.val from f.property).fderiv_right (by simp)).clm_apply contDiff_const

def smoothD (μ : Space) : Smooth →+ Smooth where
  toFun f := ⟨directional μ f.val, directional_smooth μ f⟩
  map_zero' := by ext x; simp [directional]
  map_add' f g := by
    ext x
    change fderiv ℝ (fun y => f.val y + g.val y) x (direction μ) = _
    have F : ContDiff ℝ ∞ f.val := f.property
    have G : ContDiff ℝ ∞ g.val := g.property
    rw [fderiv_fun_add (F.differentiable (by simp) x) (G.differentiable (by simp) x)]
    rfl

theorem smoothD_commutes (μ ν : Space) (f : Smooth) : smoothD μ (smoothD ν f) = smoothD ν (smoothD μ f) := by
  ext x
  have F : ContDiff ℝ ∞ f.val := f.property
  have h := VectorField.fderiv_apply_lieBracket (x := x) F.contDiffAt
    (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    (differentiableAt_const (c := direction μ)) (differentiableAt_const (c := direction ν))
  change fderiv ℝ (fun y => fderiv ℝ f.val y (direction ν)) x (direction μ) =
    fderiv ℝ (fun y => fderiv ℝ f.val y (direction μ)) x (direction ν)
  apply sub_eq_zero.mp
  simpa [VectorField.lieBracket] using h.symm

def continuum : Chart Smooth where
  partialD := smoothD
  one' μ := by ext x; simp [smoothD, directional]
  leibniz μ f g := by
    ext x
    change fderiv ℝ (fun y => f.val y * g.val y) x (direction μ) = _
    have F : ContDiff ℝ ∞ f.val := f.property
    have G : ContDiff ℝ ∞ g.val := g.property
    rw [fderiv_fun_mul (F.differentiable (by simp) x) (G.differentiable (by simp) x)]
    change f.val x * directional μ g.val x + g.val x * directional μ f.val x =
      directional μ f.val x * g.val x + f.val x * directional μ g.val x
    ring
  commute' := smoothD_commutes

theorem smoothD_star (μ : Space) (f : Smooth) : smoothD μ (star f) = star (smoothD μ f) := by
  ext x
  have F : ContDiff ℝ ∞ f.val := f.property
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    (F.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ f.val) x (direction μ) = _
  rw [h.fderiv]; rfl

def ev (x : Point) : Smooth →+* ℂ := (Pi.evalRingHom _ x).comp smoothAlgebra.toSubalgebra.val.toRingHom
def evColour {N : ℕ} (x : Point) : Colour N Smooth →+* Colour N ℂ := (ev x).mapMatrix

theorem d_dagger {N : ℕ} (μ : Space) (M : Colour N Smooth) :
    entryD continuum μ Mᴴ = (entryD continuum μ M)ᴴ := by
  apply Matrix.ext; intro a b; exact smoothD_star μ (M b a)

theorem d_constant (c : ℂ) (μ : Space) : continuum.partialD μ (algebraMap ℂ Smooth c) = 0 := by
  ext x; change fderiv ℝ (fun _ : Point => c) x (direction μ) = 0; simp

#print axioms smoothD_commutes
#print axioms continuum
#print axioms d_dagger
end
end AdS5CFT4.Gauge
