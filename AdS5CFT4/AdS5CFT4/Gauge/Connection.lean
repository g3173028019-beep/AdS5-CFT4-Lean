import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! # The local nonabelian connection of four-dimensional SYM

A chart is a commutative coefficient ring equipped with *four commuting coordinate
derivatives*. Matrix indices are actual finite colour indices, independent of the
four spacetime indices. The polynomial chart is an unconditional example.
We use the complexified anti-Hermitian connection coefficient B = −i A; dagger and
the physical real slice are separate restrictions, not inferred from complexification.
Finite changes of frame may depend on position; no `∂g = 0` hypothesis occurs. -/
namespace AdS5CFT4.Gauge

abbrev Space := Fin 4
abbrev ScalarLabel := Fin 6
abbrev Colour (N : ℕ) (R : Type*) := Matrix (Fin N) (Fin N) R
abbrev Connection (N : ℕ) (R : Type*) := Space → Colour N R

structure Chart (R : Type*) [CommRing R] where
  partialD : Space → R →+ R
  one' : ∀ μ, partialD μ 1 = 0
  leibniz : ∀ μ f h, partialD μ (f*h) = partialD μ f*h + f*partialD μ h
  commute' : ∀ μ ν f, partialD μ (partialD ν f) = partialD ν (partialD μ f)

/-- Algebraic spacetime fields with honest coordinate derivatives, over arbitrary constants. -/
noncomputable def polynomialChart (K : Type*) [CommRing K] : Chart (MvPolynomial Space K) where
  partialD μ := (MvPolynomial.pderiv μ).toLinearMap.toAddMonoidHom
  one' μ := by simp
  leibniz _ _ _ := MvPolynomial.pderiv_mul
  commute' := MvPolynomial.pderiv_comm

variable {R : Type*} [CommRing R] {N : ℕ}

def entryD (p : Chart R) (μ : Space) : Colour N R →+ Colour N R where
  toFun M i j := p.partialD μ (M i j)
  map_zero' := by ext; simp
  map_add' M K := by
    ext i j; exact map_add (p.partialD _) (M i j) (K i j)

theorem entryD_apply (p : Chart R) (μ : Space) (M : Colour N R) (a b : Fin N) :
    entryD p μ M a b = p.partialD μ (M a b) := rfl

@[simp] theorem d_one (p : Chart R) (μ : Space) :
    entryD p μ (1 : Colour N R) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [entryD_apply, h, p.one']

theorem d_mul (p : Chart R) (μ : Space) (X Y : Colour N R) :
    entryD p μ (X*Y) = entryD p μ X * Y + X * entryD p μ Y := by
  ext i j
  simp [entryD_apply, Matrix.mul_apply, p.leibniz, Finset.sum_add_distrib]

theorem d_comm (p : Chart R) (μ ν : Space) (X : Colour N R) :
    entryD p μ (entryD p ν X) = entryD p ν (entryD p μ X) := by
  ext i j; exact p.commute' μ ν _

theorem d_trace (p : Chart R) (μ : Space) (X : Colour N R) :
    p.partialD μ X.trace = (entryD p μ X).trace := by
  simp [Matrix.trace, Matrix.diag, entryD_apply]

def bracket (X Y : Colour N R) := X * Y - Y * X

def cov (p : Chart R) (B : Connection N R) (μ : Space) (X : Colour N R) :=
  entryD p μ X + bracket (B μ) X

def curv (p : Chart R) (B : Connection N R) (μ ν : Space) :=
  entryD p μ (B ν) - entryD p ν (B μ) + bracket (B μ) (B ν)

theorem curv_skew (p : Chart R) (B : Connection N R) (μ ν : Space) :
    curv p B ν μ = -curv p B μ ν := by unfold curv bracket; abel

@[simp] theorem curv_self (p : Chart R) (B : Connection N R) (μ : Space) :
    curv p B μ μ = 0 := by simp [curv, bracket]

theorem cov_mul (p : Chart R) (B : Connection N R) (μ : Space) (X Y : Colour N R) :
    cov p B μ (X*Y) = cov p B μ X * Y + X * cov p B μ Y := by
  simp only [cov, bracket, d_mul]; noncomm_ring

theorem curvature_on_adjoint (p : Chart R) (B : Connection N R) (μ ν : Space)
    (X : Colour N R) :
    cov p B μ (cov p B ν X) - cov p B ν (cov p B μ X) = bracket (curv p B μ ν) X := by
  simp only [cov, bracket, curv, map_add, map_sub, d_mul, d_comm p μ ν]
  noncomm_ring

/-- Nonabelian Bianchi identity, without field equations. -/
theorem bianchi (p : Chart R) (B : Connection N R) (μ ν ρ : Space) :
    cov p B μ (curv p B ν ρ) + cov p B ν (curv p B ρ μ) + cov p B ρ (curv p B μ ν) = 0 := by
  simp only [cov, curv, bracket, map_add, map_sub, d_mul, d_comm p μ ν,
    d_comm p μ ρ, d_comm p ν ρ]
  noncomm_ring

def changeFrame (p : Chart R) (g : (Colour N R)ˣ) (B : Connection N R) : Connection N R :=
  fun μ => ((g : Colour N R) * B μ - entryD p μ (g : Colour N R)) * ↑g⁻¹

def conjugate (g : (Colour N R)ˣ) (X : Colour N R) := (g : Colour N R) * X * ↑g⁻¹

/-- Left connection on matrices of fundamental columns. -/
def fundamental (p : Chart R) (B : Connection N R) (μ : Space) (X : Colour N R) :=
  entryD p μ X + B μ * X

theorem fundamental_change (p : Chart R) (g : (Colour N R)ˣ) (B : Connection N R)
    (μ : Space) (X : Colour N R) :
    fundamental p (changeFrame p g B) μ ((g : Colour N R) * X) =
      (g : Colour N R) * fundamental p B μ X := by
  simp only [fundamental, changeFrame, d_mul, mul_assoc, Units.inv_mul_cancel_left]
  noncomm_ring

theorem curvature_on_fundamental (p : Chart R) (B : Connection N R) (μ ν : Space)
    (X : Colour N R) :
    fundamental p B μ (fundamental p B ν X) - fundamental p B ν (fundamental p B μ X) =
      curv p B μ ν * X := by
  simp only [fundamental, curv, bracket, map_add, d_mul, d_comm p μ ν]
  noncomm_ring

/-- Transport around an infinitesimal plaquette transforms by conjugation even
for a position-dependent frame. The proof probes the fundamental connection, so
no ambiguity by a central scalar remains. -/
theorem curvature_change (p : Chart R) (g : (Colour N R)ˣ) (B : Connection N R) (μ ν : Space) :
    curv p (changeFrame p g B) μ ν = conjugate g (curv p B μ ν) := by
  have h := curvature_on_fundamental p (changeFrame p g B) μ ν ((g : Colour N R) * 1)
  rw [fundamental_change, fundamental_change, fundamental_change, fundamental_change,
    ← mul_sub, curvature_on_fundamental, mul_one, mul_one] at h
  have h' := congrArg (fun X : Colour N R => X * (↑g⁻¹ : Colour N R)) h
  simpa only [conjugate, mul_assoc, Units.mul_inv, mul_one] using h'.symm

theorem deriv_inverse (p : Chart R) (g : (Colour N R)ˣ) (μ : Space) :
    entryD p μ (↑g⁻¹ : Colour N R) =
      -((↑g⁻¹ : Colour N R) * entryD p μ (g : Colour N R) * ↑g⁻¹) := by
  have h := d_mul p μ (g : Colour N R) (↑g⁻¹ : Colour N R)
  rw [Units.mul_inv, d_one] at h
  have u : (g : Colour N R) * entryD p μ ↑g⁻¹ = -(entryD p μ (g : Colour N R) * (↑g⁻¹ : Colour N R)) := by
    rw [eq_neg_iff_add_eq_zero]; simpa only [add_comm] using h.symm
  have v := congrArg (fun X : Colour N R => (↑g⁻¹ : Colour N R) * X) u
  simpa only [Units.inv_mul_cancel_left, mul_neg, mul_assoc] using v

theorem cov_change (p : Chart R) (g : (Colour N R)ˣ) (B : Connection N R) (μ : Space)
    (X : Colour N R) :
    cov p (changeFrame p g B) μ (conjugate g X) = conjugate g (cov p B μ X) := by
  simp only [cov, changeFrame, conjugate, bracket, d_mul, deriv_inverse, sub_mul, add_mul,
    mul_sub, mul_add, mul_neg, mul_assoc, Units.inv_mul_cancel_left]
  abel

#print axioms bianchi
#print axioms curvature_change
#print axioms cov_change
end AdS5CFT4.Gauge
