import AdS5CFT4.Moduli.Transport
import AdS5CFT4.Gauge.RealForm

/-! The same color separation |x_a−x_b|² controls the vector Higgs term.
Here the source is not an imposed particle spectrum: evaluate the
shared smooth 4d covariant derivative ∂μX−i[Aμ,X] on constant vacuum
scalars, one Euclidean polarization at a time. General smooth scalar
and gauge perturbations are also expanded with their mixed term intact. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix
open scoped Matrix BigOperators

def constantSmoothColor {N : ℕ} (A : Color N) : Gauge.Colour N Gauge.Smooth :=
  A.map (algebraMap ℂ Gauge.Smooth)

theorem evaluate_constant {N : ℕ} (p : Gauge.Point) (A : Color N) :
    Gauge.evColour p (constantSmoothColor A) = A := by ext; rfl

theorem derivative_constant {N : ℕ} (μ : Gauge.Space) (A : Color N) :
    Gauge.entryD Gauge.continuum μ (constantSmoothColor A) = 0 :=
  Matrix.ext fun a b ↦ Gauge.d_constant (A a b) μ

theorem evaluate_smooth_smul {N : ℕ} (p : Gauge.Point) (c : Gauge.Smooth)
    (A : Gauge.Colour N Gauge.Smooth) :
    Gauge.evColour p (c • A) = (Gauge.ev p c) • Gauge.evColour p A :=
  Matrix.ext fun a b ↦ (Gauge.ev p).map_mul c (A a b)

theorem evaluate_physicalD {N : ℕ} (p : Gauge.Point) (A : Gauge.Connection N Gauge.Smooth)
    (μ : Gauge.Space) (X : Gauge.Colour N Gauge.Smooth) :
    Gauge.evColour p (Gauge.physicalD A μ X) =
      Gauge.evColour p (Gauge.entryD Gauge.continuum μ X) +
        (-Complex.I) • bracket (Gauge.evColour p (A μ)) (Gauge.evColour p X) := by
  simp only [Gauge.physicalD, map_add, evaluate_smooth_smul, Gauge.bracket, map_mul, map_sub, bracket]
  rfl

theorem vectorHiggs_entry {N : ℕ} (p : Gauge.Point) (A : Gauge.Connection N Gauge.Smooth)
    (μ : Gauge.Space) (x : Positions N) (I : Fin 6) (a b : Fin N) :
    Gauge.evColour p (Gauge.physicalD A μ (constantSmoothColor (diagonalScalars x I))) a b =
      Complex.I*(displacement x a b I : ℂ)*(Gauge.evColour p (A μ) a b) := by
  rw [evaluate_physicalD, derivative_constant, map_zero, zero_add, evaluate_constant]
  simp only [bracket, diagonalScalars, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, displacement, Complex.ofReal_sub]
  ring

/-- Actual mixed gauge-scalar kinetic trace, at any spacetime point and
for arbitrary smooth Aμ. Its diagonal mass operator is the same m² as
the scalar Hessian. The common scalar kinetic normalization is 1/(2g²);
no equality of this common prefactor to one was assumed. -/
theorem vectorHiggs_trace {N : ℕ} (p : Gauge.Point) (A : Gauge.Connection N Gauge.Smooth)
    (μ : Gauge.Space) (x : Positions N) :
    let D := fun I ↦ Gauge.evColour p (Gauge.physicalD A μ (constantSmoothColor (diagonalScalars x I)))
    (∑ I, ((D I)ᴴ * D I).trace.re) =
      ∑ a, ∑ b, massSq (displacement x a b) * Complex.normSq (Gauge.evColour p (A μ) a b) := by
  dsimp only
  simp only [trace_adjoint_mul_self, Complex.ofReal_re, frobeniusSq, vectorHiggs_entry,
    Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal, massSq,
    Finset.sum_mul, sq]
  conv_lhs => enter [2,I]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

def smoothScale (t : ℝ) : Gauge.Smooth := algebraMap ℂ Gauge.Smooth (t:ℂ)

theorem partial_scaled {N : ℕ} (t : ℝ) (μ : Gauge.Space) (Y : Gauge.Colour N Gauge.Smooth) :
    Gauge.entryD Gauge.continuum μ (smoothScale t • Y) =
      smoothScale t • Gauge.entryD Gauge.continuum μ Y :=
  Gauge.slotD_smul_const Gauge.continuum (smoothScale t) (Gauge.d_constant (t:ℂ)) (.inl μ) Y

theorem eval_bracket {N : ℕ} (p : Gauge.Point) (A B : Gauge.Colour N Gauge.Smooth) :
    Gauge.evColour p (Gauge.bracket A B) = bracket (Gauge.evColour p A) (Gauge.evColour p B) := by
  simp [Gauge.bracket, bracket]

def smoothGaugeDisplacement {N : ℕ} (A : Gauge.Connection N Gauge.Smooth) (t : ℝ) :
    Gauge.Connection N Gauge.Smooth := fun μ ↦ smoothScale t • A μ

def smoothScalarDisplacement {N : ℕ} (x : Positions N) (Y : Fin 6 → Gauge.Colour N Gauge.Smooth)
    (t : ℝ) (I : Fin 6) : Gauge.Colour N Gauge.Smooth :=
  constantSmoothColor (diagonalScalars x I) + smoothScale t • Y I

/-- Exact (not series-truncated) smooth covariant kinetic response. The
linear oscillator contains both the scalar-gradient and gauge field,
and the remaining scalar-gauge interaction carries the explicit t². -/
theorem covariant_root_jet {N : ℕ} (p : Gauge.Point) (A : Gauge.Connection N Gauge.Smooth)
    (μ : Gauge.Space) (x : Positions N) (Y : Fin 6 → Gauge.Colour N Gauge.Smooth)
    (t : ℝ) (I : Fin 6) (a b : Fin N) :
    Gauge.evColour p (Gauge.physicalD (smoothGaugeDisplacement A t) μ
      (smoothScalarDisplacement x Y t I)) a b =
      (t:ℂ) * (Gauge.evColour p (Gauge.entryD Gauge.continuum μ (Y I)) a b +
        Complex.I * (displacement x a b I : ℂ) * Gauge.evColour p (A μ) a b) -
      (t:ℂ)^2 * Complex.I * bracket (Gauge.evColour p (A μ)) (Gauge.evColour p (Y I)) a b := by
  rw [evaluate_physicalD]
  simp only [smoothScalarDisplacement, smoothGaugeDisplacement, map_add, derivative_constant, map_zero,
    zero_add, partial_scaled, evaluate_smooth_smul, evaluate_constant]
  have hs : Gauge.ev p (smoothScale t) = (t : ℂ) := rfl
  rw [hs]
  simp only [bracket, diagonalScalars, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    smul_eq_mul, displacement, Complex.ofReal_sub]
  ring

theorem linearized_root_gauge_invariance (d : RealSix) (u : ComplexSix) (A α : ℂ) (I : Fin 6) :
    (u I-Complex.I*(d I:ℂ)*α) + Complex.I*(d I:ℂ)*(A+α) =
      u I + Complex.I*(d I:ℂ)*A := by ring

#print axioms vectorHiggs_trace
#print axioms covariant_root_jet
end AdS5CFT4.Moduli
