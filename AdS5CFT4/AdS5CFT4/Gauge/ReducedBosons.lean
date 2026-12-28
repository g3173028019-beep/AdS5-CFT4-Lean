import AdS5CFT4.Gauge.Connection
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! # Six scalar fields and the Yang–Mills trace density

The disjoint sum is a *bookkeeping index*: derivatives along a scalar label are
identically zero. We have not added any physical spacetime dimensions. Write
Bμ = −i Aμ and YI = −i XI. Then the three sorts of H are −i Fμν,
−i Dμ XI, and −[XI,XJ]. On the compact real slice the signed Lorentzian
prefactor is +1/(4g²), the Euclidean one −1/(4g²), with fundamental unnormalized
trace over ordered pairs of labels. No fermions, theta term or global gauge bundle
are included in this local bosonic density. -/
namespace AdS5CFT4.Gauge

open scoped BigOperators
abbrev Label := Space ⊕ ScalarLabel
abbrev Bosons (N : ℕ) (R : Type*) := Label → Colour N R

variable {R : Type*} [CommRing R] {N : ℕ}

def pack (B : Connection N R) (Y : ScalarLabel → Colour N R) : Bosons N R := Sum.elim B Y

def slotD (p : Chart R) : Label → Colour N R →+ Colour N R := Sum.elim (entryD p) (fun _ => 0)
def baseD (p : Chart R) : Label → R →+ R := Sum.elim p.partialD (fun _ => 0)

def coupled (p : Chart R) (C : Bosons N R) (i : Label) (X : Colour N R) :=
  slotD p i X + bracket (C i) X

def tensor (p : Chart R) (C : Bosons N R) (i j : Label) :=
  slotD p i (C j) - slotD p j (C i) + bracket (C i) (C j)

theorem tensor_skew (p : Chart R) (C : Bosons N R) (i j : Label) :
    tensor p C j i = -tensor p C i j := by unfold tensor bracket; abel

@[simp] theorem tensor_spacetime (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R)
    (μ ν : Space) : tensor p (pack B Y) (.inl μ) (.inl ν) = curv p B μ ν := rfl

@[simp] theorem tensor_mixed (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R)
    (μ : Space) (I : ScalarLabel) : tensor p (pack B Y) (.inl μ) (.inr I) = cov p B μ (Y I) := by
  simp [tensor, slotD, pack, cov]

@[simp] theorem tensor_internal (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R)
    (I J : ScalarLabel) : tensor p (pack B Y) (.inr I) (.inr J) = bracket (Y I) (Y J) := by
  simp [tensor, slotD, pack]

@[simp] theorem coupled_spacetime (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R)
    (μ : Space) (X : Colour N R) : coupled p (pack B Y) (.inl μ) X = cov p B μ X := rfl

@[simp] theorem coupled_internal (p : Chart R) (B : Connection N R) (Y : ScalarLabel → Colour N R)
    (I : ScalarLabel) (X : Colour N R) :
    coupled p (pack B Y) (.inr I) X = bracket (Y I) X := by simp [coupled, slotD, pack]

theorem conjugate_sub (g : (Colour N R)ˣ) (X Y : Colour N R) :
    conjugate g (X-Y) = conjugate g X - conjugate g Y := by
  simp [conjugate, mul_sub, sub_mul]

theorem conjugate_mul (g : (Colour N R)ˣ) (X Y : Colour N R) :
    conjugate g (X*Y) = conjugate g X * conjugate g Y := by
  simp [conjugate, mul_assoc, Units.inv_mul_cancel_left]

theorem conjugate_bracket (g : (Colour N R)ˣ) (X Y : Colour N R) :
    conjugate g (bracket X Y) = bracket (conjugate g X) (conjugate g Y) := by
  simp [bracket, conjugate_sub, conjugate_mul]

def gaugeTransformed (p : Chart R) (g : (Colour N R)ˣ) (B : Connection N R)
    (Y : ScalarLabel → Colour N R) :=
  pack (changeFrame p g B) (fun I => conjugate g (Y I))

theorem tensor_covariant (p : Chart R) (g : (Colour N R)ˣ) (B : Connection N R)
    (Y : ScalarLabel → Colour N R) (i j : Label) :
    tensor p (gaugeTransformed p g B Y) i j = conjugate g (tensor p (pack B Y) i j) := by
  cases i with
  | inl μ => cases j <;> simp [gaugeTransformed, curvature_change, cov_change]
  | inr I =>
    cases j with
    | inl μ =>
      rw [tensor_skew _ _ (.inl μ) (.inr I), tensor_skew _ (pack B Y) (.inl μ) (.inr I)]
      simp only [gaugeTransformed, tensor_mixed, cov_change]
      simp [conjugate]
    | inr J => simp [gaugeTransformed, conjugate_bracket]

/-- Fundamental (unnormalized) matrix trace pairing, not a Hermitian norm by definition. -/
def pair (X Y : Colour N R) := (X*Y).trace

theorem pair_symm (X Y : Colour N R) : pair X Y = pair Y X := Matrix.trace_mul_comm _ _

theorem pair_conjugate (g : (Colour N R)ˣ) (X Y : Colour N R) :
    pair (conjugate g X) (conjugate g Y) = pair X Y := by
  rw [pair, ← conjugate_mul]; exact Matrix.trace_units_conj _ _

theorem pair_bracket_invariant (Z X Y : Colour N R) :
    pair (bracket Z X) Y + pair X (bracket Z Y) = 0 := by
  simp only [pair, bracket, sub_mul, mul_sub, Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle X Y Z]; abel

theorem trace_product_rule (p : Chart R) (C : Bosons N R) (i : Label) (X Y : Colour N R) :
    baseD p i (pair X Y) = pair (coupled p C i X) Y + pair X (coupled p C i Y) := by
  have h : baseD p i (pair X Y) = pair (slotD p i X) Y + pair X (slotD p i Y) := by
    cases i <;> simp [baseD, slotD, pair, d_trace, d_mul, Matrix.trace_add]
  have h' := pair_bracket_invariant (C i) X Y
  calc
    baseD p i (pair X Y) = (pair (slotD p i X) Y + pair X (slotD p i Y)) + 0 := by rw [h, add_zero]
    _ = _ := by
      rw [← h']
      simp only [coupled, pair, add_mul, mul_add, Matrix.trace_add]
      abel

def weight (w : Space → R) : Label → R := Sum.elim w (fun _ => 1)
def euclidWeight : Space → R := fun _ => 1
def lorentzWeight : Space → R := fun μ => if μ = 0 then -1 else 1

/-- k is +1/(4g²) for the Lorentzian and −1/(4g²) for the Euclidean compact action.
Weights are diagonal inverse metric components with the internal label weight one. -/
def density (p : Chart R) (k : R) (w : Label → R) (C : Bosons N R) :=
  k * ∑ i, ∑ j, w i * w j * pair (tensor p C i j) (tensor p C i j)

theorem density_gauge_invariant (p : Chart R) (k : R) (w : Label → R) (g : (Colour N R)ˣ)
    (B : Connection N R) (Y : ScalarLabel → Colour N R) :
    density p k w (gaugeTransformed p g B Y) = density p k w (pack B Y) := by
  simp [density, tensor_covariant, pair_conjugate]

@[simp] theorem pair_neg_neg (X Y : Colour N R) : pair (-X) (-Y) = pair X Y := by simp [pair]

/-- The action is the sum of the spacetime gauge term, twice the mixed scalar-gradient
term, and the ordered scalar commutator term. There is no derivative in the last term. -/
theorem density_components (p : Chart R) (k : R) (w : Space → R)
    (B : Connection N R) (Y : ScalarLabel → Colour N R) :
    density p k (weight w) (pack B Y) = k * (
      (∑ μ, ∑ ν, w μ * w ν * pair (curv p B μ ν) (curv p B μ ν)) +
      2 * (∑ μ, ∑ I, w μ * pair (cov p B μ (Y I)) (cov p B μ (Y I))) +
      (∑ I, ∑ J, pair (bracket (Y I) (Y J)) (bracket (Y I) (Y J)))) := by
  simp only [density, Fintype.sum_sum_type, tensor_spacetime, tensor_mixed, tensor_internal,
    weight, Sum.elim_inl, Sum.elim_inr, one_mul, mul_one, Finset.sum_add_distrib]
  have h : ∀ (I : ScalarLabel) (μ : Space),
      tensor p (pack B Y) (.inr I) (.inl μ) = -cov p B μ (Y I) := by
    intro I μ; rw [tensor_skew, tensor_mixed]
  simp only [h, pair_neg_neg]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ScalarLabel)) (t := (Finset.univ : Finset Space))]
  ring

#print axioms density_gauge_invariant
#print axioms density_components
end AdS5CFT4.Gauge
