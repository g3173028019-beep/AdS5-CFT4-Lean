import AdS5CFT4.Gauge.SmoothSpacetime
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Positivity

/-! # Compact real form: Hermitian conventions and Euclidean positivity

All statements concern actual smooth matrix fields on R⁴. The matrix norm
used below is the unnormalized fundamental trace of H†H. In particular the
Euclidean density is real, positive and faithful for nonzero real coupling. -/
namespace AdS5CFT4.Gauge
noncomputable section
open scoped Matrix BigOperators ComplexOrder
variable {N : ℕ}

def phase : Smooth := algebraMap ℂ Smooth (-Complex.I)
theorem star_phase : star phase = -phase := by
  apply Subtype.ext; funext x; change star (-Complex.I) = -(-Complex.I); simp
theorem phase_square : phase * phase = -1 := by
  apply Subtype.ext; funext x; change (-Complex.I) * (-Complex.I) = -1; simp
theorem phase_constant (μ : Space) : continuum.partialD μ phase = 0 := d_constant _ _

def toSkew (C : Bosons N Smooth) : Bosons N Smooth := fun i => phase • C i
def isHermitianInput (C : Bosons N Smooth) := ∀ i, (C i)ᴴ = C i
def isCompact (C : Bosons N Smooth) := ∀ i, (C i)ᴴ = -C i

theorem compact_of_hermitian (C : Bosons N Smooth) (h : isHermitianInput C) : isCompact (toSkew C) := by
  intro i
  simp only [toSkew, Matrix.conjTranspose_smul, star_phase, h i]
  apply Matrix.ext; intro a b
  apply Subtype.ext; funext x
  change -phase.val x * (C i a b).val x = -(phase.val x * (C i a b).val x)
  exact neg_mul _ _

def physicalD (A : Connection N Smooth) (μ : Space) (X : Colour N Smooth) :=
  entryD continuum μ X + phase • bracket (A μ) X
def physicalF (A : Connection N Smooth) (μ ν : Space) :=
  entryD continuum μ (A ν) - entryD continuum ν (A μ) + phase • bracket (A μ) (A ν)

theorem d_cov_convention (A : Connection N Smooth) (μ : Space) (X : Colour N Smooth) :
    cov continuum (fun ν => phase • A ν) μ X = physicalD A μ X := by
  simp only [cov, physicalD, bracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem curvature_convention (A : Connection N Smooth) (μ ν : Space) :
    curv continuum (fun ρ => phase • A ρ) μ ν = phase • physicalF A μ ν := by
  have d (i : Space) (M : Colour N Smooth) : entryD continuum i (phase • M) =
      phase • entryD continuum i M := slotD_smul_const continuum phase phase_constant (.inl i) M
  simp only [curv, physicalF, d, bracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add]

theorem slotD_dagger (i : Label) (X : Colour N Smooth) :
    slotD continuum i Xᴴ = (slotD continuum i X)ᴴ := by
  cases i with
  | inl ν => exact d_dagger ν X
  | inr I => simp [slotD]

theorem tensor_compact (C : Bosons N Smooth) (h : isCompact C) (i j : Label) :
    (tensor continuum C i j)ᴴ = -tensor continuum C i j := by
  simp only [tensor, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, ← slotD_dagger,
    bracket, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, h i, h j, map_neg]
  have nn (A B : Colour N Smooth) : (-A)*(-B) = A*B := neg_mul_neg A B
  simp only [nn]
  abel

def normTrace (X : Colour N ℂ) : ℂ := (Xᴴ * X).trace

theorem normTrace_nonneg (X : Colour N ℂ) : 0 ≤ normTrace X :=
  (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg

theorem normTrace_eq_zero (X : Colour N ℂ) : normTrace X = 0 ↔ X = 0 :=
  Matrix.trace_conjTranspose_mul_self_eq_zero_iff

theorem ev_dagger (x : Point) (X : Colour N Smooth) : evColour x Xᴴ = (evColour x X)ᴴ := rfl

theorem ev_pair (x : Point) (X Y : Colour N Smooth) :
    ev x (pair X Y) = pair (evColour x X) (evColour x Y) := by
  change ev x (X*Y).trace = _
  rw [AddMonoidHom.map_trace]
  change (evColour x (X*Y)).trace = _
  rw [map_mul]; rfl

def hsSum (x : Point) (C : Bosons N Smooth) :=
  ∑ i, ∑ j, normTrace (evColour x (tensor continuum C i j))

theorem hsSum_nonneg (x : Point) (C : Bosons N Smooth) : 0 ≤ hsSum x C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normTrace_nonneg _

theorem hsSum_zero_iff (x : Point) (C : Bosons N Smooth) :
    hsSum x C = 0 ↔ ∀ i j, evColour x (tensor continuum C i j) = 0 := by
  constructor
  · intro h i j
    apply (normTrace_eq_zero _).mp
    exact ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => normTrace_nonneg
      (evColour x (tensor continuum C i j)))).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
        normTrace_nonneg (evColour x (tensor continuum C i j)))).mp h i (Finset.mem_univ _)))
      j (Finset.mem_univ _)
  · intro h; simp [hsSum, h, normTrace]

def euclideanDensity (g : ℝ) (C : Bosons N Smooth) : Smooth :=
  density continuum (-(algebraMap ℂ Smooth ((1/(4*g^2) : ℝ) : ℂ))) (fun _ => 1) C

/-- Exact continuum relation for physical Euclidean normalization, without trace/N. -/
theorem euclideanDensity_eq (g : ℝ) (x : Point) (C : Bosons N Smooth) (h : isCompact C) :
    ev x (euclideanDensity g C) = ((1/(4*g^2) : ℝ) : ℂ) * hsSum x C := by
  have negPair (i j : Label) : ev x (pair (tensor continuum C i j) (tensor continuum C i j)) =
      -normTrace (evColour x (tensor continuum C i j)) := by
    rw [ev_pair]; simp only [normTrace, ← ev_dagger, tensor_compact C h, map_neg, neg_mul,
      Matrix.trace_neg, neg_neg, pair]
  simp only [euclideanDensity, density, one_mul, map_mul, map_neg, map_sum, negPair,
    Finset.sum_neg_distrib, neg_mul_neg, hsSum]
  rfl

theorem euclidean_real_nonnegative (g : ℝ) (x : Point) (C : Bosons N Smooth) (h : isCompact C) :
    0 ≤ (ev x (euclideanDensity g C)).re ∧ (ev x (euclideanDensity g C)).im = 0 := by
  rw [euclideanDensity_eq g x C h]
  have z := Complex.nonneg_iff.mp (mul_nonneg (Complex.zero_le_real.mpr
    (show 0 ≤ 1 / (4*g^2) by positivity)) (hsSum_nonneg x C))
  exact ⟨z.1, z.2.symm⟩

theorem euclidean_zero_iff (g : ℝ) (hg : g ≠ 0) (x : Point) (C : Bosons N Smooth) (h : isCompact C) :
    ev x (euclideanDensity g C) = 0 ↔ ∀ i j, evColour x (tensor continuum C i j) = 0 := by
  rw [euclideanDensity_eq g x C h, mul_eq_zero]
  have hn : ((1/(4*g^2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 / (4*g^2) ≠ 0 by positivity)
  simp only [hn, false_or, hsSum_zero_iff]

#print axioms curvature_convention
#print axioms euclidean_real_nonnegative
#print axioms euclidean_zero_iff
end
end AdS5CFT4.Gauge
